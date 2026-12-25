import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
def a0 : List Nat := [234555518615963271040208897,6711447554,41075380228,45370347525,53960282118,45370609671,53960544264,53961068553,37387422306315,72572331331596,107756703354893,178125447532558,107760998453263,178129742630928,354081671974929,389266044063762,354081671909395,389266043998228,459634788175893,50583172648982,59379265671191,59379802542104,182526178594841,54981756096538,72574479077403,125351037210652,195719781388317,72574479011870,195719781322783,125353184759840,195721928937505,195728371388450,354083819720739,406860377853988,406860377788453,406862525403174,477237712031783,85771840229416,94567933251625,94568470122538,217714846175275,367281180872748,376077273894957,499222576205870,376077810765871,499223113076784,499224186818609,90170423676978,107763146657843,125355332702260,230908448968757,107763146592310,125355332636727,125357480251448,230910596517945,230912744001594,371679764320315,389272487301180,406864673345597,406864673280062,512417789546559,406866820894784,512422084644930,160547758837827,178140481818692,195732667863109,230917039951942,178140481753159,195734815412296,230919187501129,230921334984778,442057099481163,512426380595276,512426380529741,24430153806,28725579855,63089119312,282920816622902522117689425,204530908565586,239715280654419,239718501879892,239714204815445,459650894303318,486039175204951,521223547293784,450852653797465,521227842523226,521223545458779,178142092431452,208928955142237,244113327231070,178142090596447,208928418009184,244117085327457,490437758652514,525622130741347,455251237245028,525626425970789,490437756817510,208932176760935,204533591281768,208931637792873,200133397287018,244120844341355,239722260697196,239722258862189,244120305373294,525630184984687,521231599505520,525629646016625,31947657330,33021399155,31410196596,31409672309,31408623734,33021464695,31947067512,31945494649,33020809338,33020285051,33019236476,26577834109,26576785534,22281818239,3664450022650534889795930886272,67385331841,65774129282,65773604995,65772556420,67385397381,66311000198,66310475911,67384742024,67384217737,67383169162,60941766795,56645750924,274910391472269,266113224183950,266113222611087,274909317206160,274909315633297,257312834621586,556419732115603,547622564827284,547622564302997,547622563254422,556418657849495,556418657325208,556418656276633,538822176313498,538822175264923,538817880297628,279308438048925,266113761120414,266113760596127,266113759547552,279307900653729,279307900129442,279307899080867,261711419117732,261711418069157,261707123101862,560817241297064,560817239724201,543220758712490,279309511921835,274910928015532,274910927491245,274910926442670,279308974526639,279308974002352,279308972953777,270508584964274,270504289996979,560818852565172,556420267086005,560818315169974,560818313597111,552017925607608,2416735828444972180940004069566,398071263989956,3723878398533908750322635641030,20852822940068880550588606604447955,16771559798552431671032414117999344205358141673,556418653098218,402469310501104,3224898423075148020,4089534573802983673,411265403523327,3723878398533872721526152499457,18580796880121712450221644263788803,20284826292332008485207446880063755,257528946741985078720139539,20284291498606783263838792694010140,31583672463447323906333,25475914766627096899847910121705758,25476618070120846589228300695998756,113022570789,34388334222364423721257,75975725355,3070233960267881539989504987438,103893209391,71143887152,301051014280030654671950131,567357127332151,43491332411,38960820608334628917565,3603249178610241855,39551188449896945848641,39551188485081317937475,3675280382221521221,3675315566593610055,3675315569814835529,39846372388271364215115,39846372423455736303949,3711313577287061839,3711348761659150673,333675922930111125498958162,333675923362456689726525779,31288488529470415245652,336089347386791491111817557,31583672463447323906390,31584104809011551474007,340930363327552033328271704,32173968282603196322137,353021097515452191936155994,353021097659567380012011867,26566410312165589324124,33649960036470057144669,33650104160455031427422,355432160788891122726408543,355439244338615427194229088,355439244482730615270084961,26861594246142497984866,33945288085635041661283,33945288098829449793892,360275537912893099765469541,360275538129065881879253350,360275538129070279925764455,34535439789602838221160,120960507810153,129756600832362,116561923903851,116561923379564,129757137703277,120959970414958,120959969890671,129756063437168,129756062912881,47815474015675051315571,3819501138447864181,4107731514599575927,48110946184425621393785,3855534333513404795,48701314078768254816638,4215848693592887680,191337304002945,472847183614338,32174977212080062009731,226526510551428,222127925072261,235323140444550,427975384820241810414702983,508035851194760,516831944216969,503637265715594,516832481087883,508035312226700,516831405248909,4305826106662457743,3070233959382329738058779529617,113023685010,101212262803,3644649027093734715112788857238,295012141214655439283818903,114095002008,88860627353,128159419940173982030434715,2416735828444972180940004954524,106041807261,128152926073697919178445216,4125695326177268129,2416735828444972180940004069794,104429883811,398962198239209832510427557,102821106087,664304292800071915311991110453095818269099,664306290536714091588688754921885205434799,110876398000,113021522353,83493360050,5263591170488516853157416240474555842886439350,3369077396250104247,2476109802223759500195001864632,102822351289,110339461562,102823268795,3793203041324257920268678074812,691536856232048342935885582100866900300223,35569376273417611514305,38222950845386246853058,87048562582899218348249539,3070233959825051595829419381188,4341894499788001733,3793190947490656690368984846792,27747505066844585657975383476113865,58441194949686898069962,25151356648453666738968737533628875,273243506459279984385659343,110874169808,84567298513,1146423081359709051173494930149916368470526892401299931,287752387290192794472387036,111947911645,107115024862,30830530399284500837764649860338143,3260986605536088544,112487010785,37930991825216450236901,642530209001119204771914347996292357755366,4630248025539219943,110339330536,102823137769,3793203040733890052310565655018,3733781915305984538622387294701,696978715322273219143025261026268733772270,84415795587345972134682132478004564465,3733781917667456045622029193714,85080409585238431989793608843868180984,105503625721,3477185780220891642,111950074363,102286004732,295012731618618159744029181,30506011840789780536677430304969214,111413072383]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2604613738536979514824324301047637598376372785017479513149229679934664364703284337554892675717655422784863945599920816259083391619857875805359854412085832299054812598415410703551047893340430805522257826921998241938028153747558863007677661207076493463754638771479375775325947892576208823196339140988418431772591754263217710314643398172060461013561821747775274151206367561993814615601804896924872404306285006916597209166457684574612055403628441007864767409501879467219891515897856159496447493752208052947509528256183433747040061283032023081844805173860241138569347391879505985650110663923087749300436019239356666060602175638269324835008733345483778191156743694504516364354082990109479239647597553375849440648266884520447847334238544766043547159284177870140475237703128790570480218085089591247328341140885518465598703003992194981786828559125243176853188564782518277050638517596576962701359022262616398184307111095339166382846104577516862491559210393919950478026351412433432551944888675678660787808326671244336949270849499489501232626528116820012223711654504024459907421063576790498859033042707949620826764470340316718402313083660293959732908236654373447720824712809724827527060923698493754569849371807924176272094748043288575426722522334572917633728255936972471906565465040595080580564842705717318400197732445126985305132659726976331716872638591979985100488909555591989198174537801131649230805941853644658980655285553057210322192078829264907935373946546056000677470370142854892090668451826092268206225256887728158690493196026075305130397201814593589691313148901374703863808268991807294971085201540649587100790435606976972344140414737033697088839316137520900874358424714825848906263663058959007574045866108221714337346731201001613251616722674036103336276680238900735580638066955156638370201411035319698436950575476547606200963192950646543017978824082449307227374595225862818100787976140652825930693480664760346511233671786413492530304114583114031062648422968884412280544221287174981000624269852253117294328054177324476960236253789947298408700773039969456175842561377622297103657714677625299126491384534176188817959542501934010856646914161338540059524278272342993063181649096831196711447587428472790557373777896259951522555353728023471022469425004320681397243271158817187102987786693150980149784179096182812303862166622415047072666637987998508022855487827751113445814058522474958928150877321515225156386169176491657991521268606464238637457244007657218151813809128777790729728240062496551432833358944211071937327216651831193834660530711715696493268814376932198418060019143270483528672760451855896848830989822110460157062419600611815092558313787547342458383357142727845519849945421899827599261460305763112337912126579282776256715050751919148474721306717054899054258326469115611993798028615430775658753012666073034967416541059074128292917978037770533846388180956724096409986456808849305890023180728694403035915291807188043336188276020162284973629631310075726659341689104256149275585939386670068914098951877385737687224239242292710580967397127907349116029432103434766941566499703902888301042923005799496422203151376387247441753672239514093223995358457604105410117473113547250679299926035574527947304090592901952560585187908816918407116662052826895524863216713834244999267283235516226555563625512624429059505157417169397093885850718675791735081112250443220560367430176005041596053589311421737623743621358981262026724455782572774942660294423675832494360634880587765200519317404821328272667310549476599271138883906554614038118327543600588929060415367379666525534143595896144832952902545055389457729844418574653737488959049400077678083843652828714450680478724719031493996005306665645618537072125852623288870827609731310621695842939323922132846706291244955063951534901237519034030830678879998256709695032152497198526033333911640077592326166407253741365564668376647574557325364282179141359628654944621615616250645806990014838840092309546282390498397709010536366054909181968546130483579094341075107724784029781805124593414630880042501982805465200282334412220861125433210913901158836897931329538)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [102286266880,696982703330828670541330989334585740628483,696982703330828670541331043375582245818885,287752387290192760381084167,81092076481532481588218929402447565320,102822875659,295005647204097173703234060,79196951053,1010230405321830141081739137553,114739163867353604158510205809103111799520512774680,3477185746129523225,3477185747471667739,3070233965875637697401241178652,85080734143412216745472401551610253858,206039913584936920983415799535447380515,3333026603089924644,110873252389,114096837158,110874038823,113021456937,34535439789602838319658,25475914766626949073676149126500908,3260951416867000877,110875087406,696982703249669319146011483929693956575795,3369077396250104376,2476109802223759500195001864761,3477185776999666234,30993968323178136404222333468774971,308311358446291260796277309,302259497341747723753034302,4233768524702356031,112486945344,3733781919438451563085982208578,8600692518713758092571375420576326,3837508939079094856,3109856503267827205040684044876,2416716485631858346873209131597,30830530399284500837764638853993038,20284826292332008431080655447265871,30830530399284500837729454481379920,696982703330828670541331331641151360602708,25475914766627096899847914417197653,85080409585238428742427960376222749272,3070237594866759871129879515737,25475914766626949163754738743677531,60064508428173338612317,38223563444901229498974,3545608987804849924843509060191,25151406184192814905302504451314273,3070233965875691740596769231459,36601673306234560221797,19311131982071885530319834742985320,208709323048358604323386936292168143471,3477194561013027441,3477194560209850995,18554916987880809282425836801972385876824101496,696982703330828670541331331641142769619579,18555559510109817453162122857941545811464327816,89888015743992727047366197773692391187617533563570,2436553755751270367225032512180,605617590686077565457104743955180897550341454559885333816496788188,163513867845643280026636387312245510891,769333375176724686659641662088102290853468763126666164,3369077396250104757,226094366044209965587731383,696982703330828670541331277584759812527034,4035504567581643707,310731275328023099819660220,4035491371831497661,769333375176724686659641662088102290853477559219688442,168831915732862107413519435670656062461,9220253525201970136651192017719774680737106832915089331199]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2886117619557795168323355647557862472767810343074224052534824361532327350890105029239605022630799199364658039060469807235877141394472218093191964203284650249136444192772507988180386563775247124222291254449985242475210293511766239285225961229748769584673464294730839348809261901206361287307692698823349280422074515522679846925320670664843350748886170906431179069989079590521523331984581676738352109321356477017492558470282275607004964265107576081979616434476640082508647991734522021485179207282714645544463611989334880556102042880134359504887347371383976121830045977753873986885111694098966858684654653393532273321801808345426715401038913134738750015266612329978505634687942078731883242166931060715633958433038166758305626545993897185374021239377651076894262557841246655343841315197134524475458068388626132893945186050869189132568638690542551539705762433583042832219624460569645178263338696810992180130383717011057724310281203703762010997450725611546892821713804495378797629006679087280601124211329399425223922335588710860308195214241261425508258860135515249464600491199335359098066948689331251881111933824946546593489984560362343519495137198970124733665987075810670511824641468070496890405415695769912258178227797670247617332957827379353666588392988189915895961211902082485843873607563899118121070209688767802662252115903481899702394381432685384479607078862470416963570423870344897064652671041444470753235574340317343255532260216720832876164373318854739914502262569395130744436530330024758193727751069825997347726881342683574118344010331790938112279789072591426613816012446584301941767413198681475557080340116132941562007523424080453956193928002499097996908879232319036049285425070072061915635967649577682551371416365223855123511762764948649101772454330134772319672269943019305791885112900456120840492869711954232924513060071252215436817651949095022651888601565723496557142919323695278866682146363121603856363821012046457243340379419371633546888763353670602201406342395032256721704281554123068585705828061627923711635659587195056060625512240967629332999189981039033846339805566169736569722675382110692275756757301763662854978785761435573592817759160159586925492316210966016129935167709281308372845649739833786319372168363093490667851763977932186968473804570967122167271689499512484565145258928726285629108610214094649944416327745363748769426436715077737399960745894215079184484851812581997128262767540047382737319782401805080720041533635564906632988952119965650294316005738415781327697255583573023076325198506916417874451206347646650372743547615235320014041381493189842486823244897278520126407798099415407565783314027885758625319614730273803290663785575065919832415978708931968178480427964920547493788524994177631385439593819155581019789113106459510304994871683602730033181720205626045595574479412222921262343114539869831225413435821370581060031349770259808800898223503231958723927351673263753337475676321268174180603042776287952200932982220511495000338000345249519242621)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [229719520261562581226329118,1383071053683586575675502640647921906947107,11330118071775941227933719255681405331889820710,30506011840789780536587258002904195,454574852247070194982982791,2268179395920141925353316783240,2268179395919997801368342041737,127827432806492116108990623423626144548548026872902570756880621678733975710935143188698308,268409573888082166668006597,253892933046530587658666920029402666327,137757814835016980372136194797914899116792204498289,93912765524502525227007038829114049176455534253426,939964052963605136430976316860694142766222832213169528,30992789678531565876414271964288378,93910892163899206905205660377467702918485311395244,167502200899823163720376013073421571504,6302253290346000805729393319477174036152227735474967844343,3369077396250105336,1881896165367347571827008935419,1143454774656780919113942831897551765684382355513120255]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9038743575413524038202169691211344477838311104016834819828654173765022968695853706982917041195390005351737623190112609705151928530344262453087830130619528271104798416280295933024964274096704245948046585828934174825712382969130835363504536402201980077522361820018427714938376162739158753020355995772618430714164898066144127997435405049701402598961426005513807274150894356585347489881070400411430651322184760518834900296540572859964090043068028989255583849002011640134803803588447269053910998498418650629673253899811482767870455657949693665772536086708972590460984000313014136342008927269641251570137099690670587481165073115908386213908671611820944955181108385018256529642739916798931457338666555852558754562872831101707357774208184898513390151987900834913489332322161944307859295053480104021899973296824723827638411601348573061242104572636795295323417207682496160601599598241003265312071929554028313684908596064034561112888847568790723506071791978302810732447360990134068770069539473764546930513997407104019960274958353488700591932661320191312882666669958797393093304710018265499653604415492927512889626537469916384233266826491971103822019987124519849191300795627381512678055639418289973838929324696791403347608546569947692276941277119565082218765558436954428987927727123953519817867838296620428643679378050067267282464519187386956574890234968670948864532203960095209634653077118613828852841143100151877410604327383124394350195325845414125864449841880167151623539214870330743994135797928498616557319229145251574133939504976378110457299260721442786522379922700638574141529918963446681302885978844409389935439287897105821241773886887988270192600742676599344196082517998584744802676178756149938794079880653538847883815863844451846559305736713697555910706544323981557374423689307343370357849177784417519363181303391695569728542885049043628065346665437453090360195595353969323516776670798780704280630578250232583272609019344455052229198100658677008326459600691631800349919944765687745395903440893395296233470137566683852505893232837309061924219630483453934749670006361424533120776199298198191399809739804651711624788307670888466052729294340290087340636340114280280439953148352644009158169845476828162936690822688402279137825551197492750326666982697102606243454900092534847860802341780585099185236181156512781185852443162355533621814895592853776680530902354901253926995269262027513808938439862459923371538938578517573154669017772141239345604939810187845047628995749039794192508929155124562647059855955082551972035206743785897326780819189217087458531205264277362368137650076696353197851467441491357104280764983468588337236625426129192791305936616345496347422305726600657703883601013054223033824478061009995615601622512591844207087163225615734631821336393925262040379017623425813206200223356)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11240915090981818735418357318105210205590656532,9318150636877451458326004807813109496064341855944027051549,153544414052531868422849261762176652831,10973224405721326509803093583754330665767048742,2846554257364850215,760351352782753878340561071966731363163117743478740599,304684728561435145441515128,1372185341336703790170422766253609283884667,11463731953600977405420612839046350453916210895,114741705684033830130734413679283952974391093237456,7700185565362701071477117840137249236778696047355537823447,769318028472857851051608492404955925961799602043000591,957901065368815115233848090866190930875162324389042037,229723505208754641722578814,1881894954670117901830983161731,17039816676437517644201890550110716361097058185,769325336917703033142332284463440410440428031118317511,109264279496,305886274782535427839039444,302259497341767516307396565,104432244694,305886274782583811182499802,229723505208754641722578910,46773717442734416140222692635035884433138947463143,9367684342162494949406942328470696691272403891703652030443,3038499322414061907833082359360086628994010671779860303696095088953856442002577407]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2694598008555825719687429148636145243815216935179834708632564339660669476466060702605182537107524430146443890446345777162000621514636092595112148189466356630500135162597477954914695721477738135144914178669870986355404018013705554570627811553638059798462970038211336803120115232100054239648621339843207634397148147688985882521118890043791316462948235857085862754741789936856515496700629560879790875309252730923611162781032610757932831992052619650900821767557495303623976324234691284608759745091367270867071684313908004287728298039913117397696064754421636652611200476501238347630539597860556065453814313655598322730716143645662356343577070438539633049512884073680899737864492722295100026209796539779879419405439281190114212773044224085113467293406290746066626580862408674373877568676633352938771987961259842584322796626988959886184932283804816530264565558866347565159561685722691853566615568692849605140066408151666014627326889534693051044169148918767152987929647124983409541743032044667506856286847318018191700748117190149498211086214382701134345683863691329759663241317395129678138138934570143788355980639043505639615347645118084653782644191323143763432258015784483048044727670076002430186421127317621178237296181896525873543495040286046345721956027277071592175936641373431036828892960148451421860273667013987185496614918906807647282753948017676069270598829258207925263746497792838513251577948441217644411311095688803866024486546069494186226917709035738629892260181448967730503197875995967212521293727752893891890347132377911589434478541397938667230566889056702597392899318128021667102694416467427244092392911160980706693965504398109401563966565070332077023958082697000921531677758728386983091296275467081602720083939465740966619318259752126867006989281417874702329392793574960401923661819909187700462903318422233341908129923092628849388951877860208585034825745869715964452301051004882793460057434531926149395033572918204425013112125224211489428573799513403942453238052511022475958567497820995824945624680815131733885255012883280168568732286059540614705984000284800718074915858364295358388822970238209285696085208287975825895882433491155591690406595492187780947817838714573776476803386456762363051852579561786838306045360584995168080225295965632567507475660575888747001022576412373800129419270280616755954354093933825392793311435616106209811961957059764515314662092700464119205197847794529701923007557942150687017735238595775024083553005146071505792641896254185890710351588939948529700256002453690974263616971568349314578031079966461894469181275590139658770592056539845483589365129352510871218988651408944085806009788690093487293883236363010854740124346479579279485314720774430094836476363530341381226172733597777747201744847183222808462813711162660127524151659996437055296807324445362115632931278589)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [110337497151,102821304384,85080896363065286210804340662056949830,13471011355672093955103893530781914388577622089,2991065041759606170366187477098,4071369955120152699313783069570611414886480696500673979774724700903535,36601799413621734381681,115708041330,3179184781248341435964895008884,4161728521779615861,674707089974923788363528065332253461486269962476517111448143829120,227304768053752241341732994,2810389120366844035,11463731951607135411743239029690639863495694681,284086704983006175605200390763858452074259665361449060417710519305311972333933,11463731948280901178208638979489495199440607672,8519902906998279781670700210605095284444240330,299849025210905841101969867,25151356629110853625134670737807834,1227283948225165889805998639039794145859872632918219234,33264320470571521794713571252214244,7847134526699538916448995514981938999629231850896705886700,149815381558365832370003592156699623679055829047803,1257835839918341069751038706202296307718655]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 184745716478691304090972733992849726004662464251239173565449012506184975972475665311963771800727914167157687772104604106185177148859148601153651111873124669490662561970712215681099447759145742888216456897094085809258754719574608944197729553175162482961886906660027113896510786216596435821186834755471465777345999655332414589774997588992354340942969409826356740866111646623528600304481722065155577272399069432074800652677080417308163782577956065578434130701654586431823199042928996707456717506868250594464671983120503509822807841549292994846719882941429056050330315888958299091034870569082642412345194973872884138557327152496247661658426922666490182076305865538391728310218683548892857424239602794645114667757318069754576876912058746956327493523355945893393892241360697351134246183244194191996310354037496222735924792195510849495876800771382757509993241286832624825839979875768879541360663319074950625426577579488327330460699665465222527294873386483176100793812711714311083260417524422749999589155923041191606375858359429531341159146780150976700357789884862483348812064267535826646103686592533074600729889000282854285773146702941357965120415125188031386549191367112174348618975694764587289291499245867302073796299712838027064808094241931479205817375235501278414289048391984065063836001651249360115291909575782642973948538215150463689538972630850583449836925017198329053734238082774844960526873901279369775100584313523052018479684000586362788258640101601462102126805811747789614439449484082704079211755943654544025093261824056231522011399174085001012071506797437249367737126640762716719201520110453664364726673027691517030015128338715820662239050945609468964559240410070245303500344600573837809325072186742285385438906481398379561084227007535782147265290527038996936441806524329246472141522444218819459319223461699190974466442905751125496893422549089947082753969459944764775145735050226768824377631384368707753516069854343077270454152096219138339925653076464249344094669484490954933967229471936402042798598579238803089404011477906066118619226205198450932428801852161774679450945763581160757267093528260363737849056023024413114674837411050447140502248317350879609054327733038529600458218440720812023690879792329531631336086156412951674504999123140264885203495800769139424625457955541623642187112878354487026726418804614862362238797827333484378345539137115676556968437450044588922493443747559588468690138932155415838037430817467094426638910074781546426564955919394235450233813677092036263306171256013397638268444413863566153257923644100383237521771944627319709628450836645845472624826150939357145361384162905571441409239132837406206628243311805342828375984847792945217005873946516270224931993084618702913560779272813335123847654268432646197848133821896599629598748)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1399381341342883444605546750425963769010859,2436495720376259463445486312109,297423793991242609477622446,297423793991225009503935151,138851264668665102506403069266277159911379885791930,2436545287220325404174139759291,11463966107086756984969322943039960651551185597,848832104045252,855429173811909,2505888062421994992503913159373,1881896164924643589893055716049,866424290089805,4161710929593572174,297422907862856752688896849,11463731922359413737842104801681010596911684475,10304672454430535894237585413512061,2436545287220325404173333502846,92450951578734858045090892202119678275972127693699,7700185545995663418191309058789390751665021277812505156493,310731275328023099817827215,45278920804454898824194400159708664362209686336671345915855888370466462647,295011697808224143180110811,295005647204026787779189725,28485087820223172221921,116242881506,422944089750552909837690216922517891485885438935769268155055053815,2232337407897719323949993558984027379047422,2377077015308984591003347819519]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 7094022996490500516709879819269174612811148814964270663678089997565892835237790806026808785376318135758143947431295412753396683268480370274106988812680226312458215921493155308343739708945041624567536963493277666511930462569630180817815728807509437374480331293161463827707143838914076469645835400872667797388391946385371745255936350733333884680334632632878751310515862960647204021366716923139016643043213638339423502466936667712441265299665182661048964131272484773304793930928786256394702751302957804702704706171601020040329323849216653683147376114157056895487518160797102044264131350288226390931318516913926742468839493506524879028203571312349553957097016997766289606381205057290495940168923792624244202377640136824147526722364763326367889079324625208894377596872508274364818764586509455228325535137802183280941321067854195373174208586492884876646284719534052741327502254543865419787185335988646926714516188253043776692381187236453221347687566753606019523618819340030060159555566525847203636824929102559506473550505628127027236463455646527769363471060033907014433179220095309123903957127398834145673288615906548110073337696697184718396788973493108346523060128886648352062111952530708334479975164927028704507974858642563873635147395806629247340423072219466059733211460331060192226954044460341732873979095182060614328120490161017436631472597011644607886083492638967751250360459984651602904612190049026292770931140953481382673312616880666970621698284391907182375523695675996285415096436955026937444240184888667709950390016260801287158444323465020702603845447599101895741423941030312858443449851577458358182611350016229440919509682670568163286067722979030541774881928334197977449113759562689614207719898802829066833931500330566896355671997905542596134727184563177405158981404792795403370934064410710955947237794742010953843601213082173931078421295370134870954271713584208187168990787852271683148238049994346040309601982654776643764563734764266354980143036469559239313096533674316093454558305488308781160599286611329386308124888094628702423781795036250739558482891556511224098446807702397607903035125805489172169829380117699162717516290236667986534180472555264647866912404621707058911541510814342200760094625537242251367083689227804501426484469436231468495242136743132769912139551360817359334279116356955475559098797199467603190280026283712529631523097365099090629967756004014766323205695449439050216262707979929676595122846695080710501495296055631196411672843284905221559313256173721915450550553909475760727821105985982596675168140872458995029029585016595179974428888321316092413994547483135684867110267327293775732219352197258555212029075275782511273719260352618493619895686396423722867736330792343992130001274566859828166745353999987754677197368026922782684623398752960187554224205365690107901)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [718444254030882932948745075926472785101810319791692802,20528274628697714228548009053461668,20528274693980003635643163840421035,20528274693980003635643154442099884,164844231745512195350458477219698384168,1233273916432602146227589113472626501181858793840352598,111949290839,3733767409819642805337719971161,3179184781248305400570537844059,93912453314057779582076920775834156208837767896443,3109852876785516261938224766333,769330817548603426689970032243796397753404451460652449,6302358057360121840471532913787376587371746829024634510806,25963385923326135991410698650820056,297423793991231611942411737,842214296933230429146225038340276654845774124212771859225991616840791017091741128744022208047429109325293,55318563462529341119988635551373633666961162992128095806306853054054966053001994279213364515821261309444845968895]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 529792121911996646504491653304226069259300720490398458623393373211185502027735091170834585863238549336006648875188921539955791522020959581963109856681212142981289247710203368687063465992378587862287178374885640875793721080759424393087893357970375216889460528062244374290224037413675588151218320680899707022817035196167209825381063977177956771507427517896561151979360370893245104871985418128008777240581090500913383390631012797519032314417193024573898333727255239998005324059936526812513120425612111804662768114196157869765654386505392488936891837466746386037230376280268834491799112999901999278278334147066572385324714655822869172679302790755763773311942829054554447791860219046451113934602071075152947757516458205015449162348263089216447650290151826512186049042108519156387040634244668700600353231358467236529520676064465182463068513018909906648651076933938553244358364253449692795915957063128917011129140811504116719469918918525840821149287937728500605526919948621056295738243151244039265653052642596892888484850143198469098714018327930092681256712581533679181746328220256686291992079264622928081154980781993252924817433309960039622299036142511704914770844833454843898533563471629758732654354380718678008808299842786984490940788418076916155005263433201594044538645198762708115308449316064459764518053690363048399052118837600071786526657012230843202276670310798422251343404870745117248014737400854888480475752499675883517423159291358831500394130922035010188558305337218340210545313394076361423903671624114088832009069482621229574001121673825760611807760017153193888060958474035368846362177202099888354347242953280139792192796707676842741598460510099460008763013962842848651004313297688953917429302446909410250006844952380949621222865497050039103492097368724930548138175969026153359813682199850754328339464014544360847340635534330769554371828136147702252541185899159251514479881483572053057561591858462941150424737849941054304379656691402513787975003878801339527530847298608814538471852445851360721754133917793620710366528905673795554590512751564812520081355095812892822454328656357403313753828123980152549403939799910742261871452076077941235722872193299523968145780130560274940923771805283053288033911541658026284277874582834130726696100316211296203662792881649539958905510508288676609397527388554951580587586595196670805887754823753625785583903095443627452414136617377105110389061794346380318073131700556574121162874745696329720734138993339271503135542126462285220800531646145577846893558206159434277175840334829984110296567616235039670715227407771679542129975511690172435327197935904225790384252121794995273045015999555901860712686468315916594609556833197526446444461532921856004516704882522456304969326274426467518914077997468133026217247165126327457593563657)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4558137662456602216,28883300220580402643788181124816586,25962752079892577412450068075028268,1399381338178639372295178808798949609479981,376077810212691,2505888062422049035699441606496,218839925682793471764897656,15416493386689754138355418243080059,104176394125671679293746889987537993631548546707585560155521181690851187856164796639248732025361538958,422944089750684629502174159509790714945060191267691820389649260543]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5518639350356524853471189429444752104216005523645181220246385090631778867117361241818719025133478849755717708590009559662233409613687668162840273077700394116983186059478536366990913986263333866237883396169968231795731272347977923363825590205234230052262488937420312575308847065991963017936662246828935799295824014047606333892329392372329116076081413189710993273070486751075710819246776895039262967424247841765942528514488547864691114199832537295850735104988120066079231070498007262072745671549656490519939513246653595462480528090876765030643300198632256876956255806749741321341884928469087580279388866233673681379058555433845381897217793601616507306423170188135776594869121202963378754692195942102299058367708222665500561441508156606564462962469613369635483322896829804653304120874665684717619355289702598897351386777142090002833253113348719034850285551914642817677981755055527216673217664038340277759715857500270598922010999171255152958410264573123604368378858426794073706808914869638207122527171344666592916315922073197038995199103901917315811294171468295931134266626667863231589316753776566611587839475099328850812059571116431087226916119687193128317684143251750321180704398306184110409639816620824991745601620727676796578534006737271354358795223254020372855618284520635248537526668426297433688763228889211577013045120300840845148344076530662000703281974122706998052021528376567996369639294826476400466031975406321130604862829134138932569050828923690305895474172017227915262015635298514500819214630487116766124763202353057993845524390313431576512402784915515575805922879187584146757449972658913033082353007423927313233167847916857599135947429063324863438210025752326090300897396995549912027821917317070296539405716454007776653222414348418264190223740869356896576152535994063340788814883214639619472095132103231080612447181567034126767970533214536670625187108451929909170010225163528936665704362737428239247024279033650705622062844654008085867010387776521173680934124722515407507392841250541025276079822052356337817200391318405633327358639895037325432613913693998822111175990366252927781205474349510491122316803829199495694018151267617859449351456128660936832311855984911940584389528573427090887238530817388990066065278804359601480122823762034327103508009500709528754152861437153383669081068816997702815505717701998533193455329049372808458734514589670608641734606700238128119787700445070389800684888581879299426850476840610004599242107872539636499577400609101623845392957944724996973933159219284040873735382388681886008438556284180267601451221546594970571832488844581669510211762421267284307484228085503714527801474699115747033875895869947380763570146030176833014230926424022939352303857749862895372898379526465735503688407177581335699520321359867546097)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [79197151237,11463731922359413737845735416116711192918401031,4053725705950601297,28383297398679474767408859229291735884865540398443903693268090803077423494,1881880443279178726104104346020,422944090559905132803417245997133131654154787560118263802024599992,93912453314057779582076920776277346447572629627345,64285221931999461837922994459837330794941600621147265504289258,37339615137756255920622,5163252723818204691525469474057903034333324377053457518221086206370303]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 109118250370759834645491411062249043160946404218997599867250521589641688114216011862529625952095311803763495648879788709030302079625797170044355084426480834542832546976067184549850013935195746106621033980013773383881894477850953319544078452753007035165150166439144463857429621494624750294554796786536023836633931508768097696096804347991294263088778065625498892546010714963620782305815576354680743770092982358734556415052722663092912627311456294343154861327928973163520989602902421792407976035622699003852627854931051062442921426847307784973009603308754313467159295613958367105090200621103699246273307688539372920723708992492774427544701729537776768060904618683690627218584081598642113491490206350271319039910943969915528372225450864562498850672982592355053665915711531074785185886064857528327684131598792191878951146916775460449953809065981910980785420762789192088205873670070517814987390655368452443936898847726586983773573959205049274990162546899142769349180805533879941314683663755398104722414239336048053229252303452007515208809428575037345778525244159296351212253690299059739991449778931611241781631727157312968838222935180439470419267516116829643233500029912722725558841265085913202333811290998164794794979268183114354189215038366131322264874772276418444950280564166800414976319081256332910072908102191849265496396027024529446331832193688266330142071587511482677031353571456221857164610741738364357926930659995801614095563495915863747342767330401668385442360629984794509445843616625723631320181313532832160444054971975457838184891310321198348770844441092913699856814218954194751124624290710198711044907285978781833186736939153154246495587084743379917031618850278880606853761501970732794747156159661515866703028412773520449943759988362226471709254561003608081814125411228611516238676039700609765601428304128927022708005221334913559581090440874255845745821541380999615577600210189628851613646746306453194231588693662491597546029802405986608874069757321333375773928878716985697739792739251576366346314835262982155509145901438713954819951485041960945444820819821314869628317163809574292630239695243894478267370231571453038579438499373892888189803975566020467524721212900414626797650785400672889418395442049575017119111426547240878869562047081288256876696349413651849323402967300829370923451246977109281561914059342288163808224270394793763292553006854882745276382551787369401599114601830926464965689817521772380912040314990628825769276617408710480824920996775210158239023988888057558950604667903926422434752902537305418030137765695056678432409889830044851492467211607378041709073481282520358835654317534633683250908758777862088641662430508539627977608400352754303804327407611154107332511412428228314298284021211892323406136157027168815629165136043775658491035948700490485768973162936539244)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3441152579250168325,30830530399284500837764638585561606,218839925682793471764898312,166173459246060642724182800826098066012,166173459226252392726390560514222236258,13827670832345931437733634192648360555548189356,27893711090961402864302,170822917258134689000876319433465176843,2525695102902987069333284627217,30506011840789780536677430304973633,101210694476,4268572015819476077871829361485,3179184781248341435960600044366,19960248367123705682864207402869587,90624074777097135730450250332198726466617804923738,2436488465492509421098804028252,422945496679814540326146050010575319638891813760656320969171182461,51629088950162807262322704653373602560578823150110658155422680,422945496679733717093170789121256033586892633875634985601647158251,2436495720376259463445486314477,6253318192379262349978088956967766990875037671279092573183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 180976678449583504060246340475543234151264311672336955996842308758915460448368079783581581956592323878596407517983821316192448318932408449025167359084053026748402795479223183253126107794056919454810746017384014780872096420306812621760094556161013334335017467594302858615633620169691340379081146671017181332737990770894847025643370705249759457772541407641179040401817896868918993661999295499480187841129455345169903188566093797488679295333347935483264174532443001850531486228780074904309619363199007616850451309525071739239678706942130705149789586634034056317797841022344124006073576122883586788206646697692721625228306316249781935732448093194933298178914253451455616386928345166529496226726113098570598739398935864448666824162137708657997104555407199158043139034822084843534941651110417278137839546098680873886272806378718777904453158595520708100186464094448860936839164054148352883621868047645307348897319033962094765008164887897555550216240173177599096027986218811204487174630638630038980596186124403351344010470232049638511450859555317921960179420729358399563368200437877549124018844917921218873717517882751104011049951397623743697238115292017629550507756954946457819492887775418425794370319149185048535906964861161692113570018880367527464097850612468667302280487190798381111026045999504515078854829127745976425447729045401464053546001641691062403396324194261653293305013785153395302999647409883151440073141530116439230802787601032033371142998253758174660745964832098048399316928909280844217052313348135770748728790799810602320408694650147555936830829038535952236429353318733164605161618471295664114192706059041919689308392374534375105633854819986847805617514481166103641457301882651645597890914186988411414135456020935132302713128052181957450833917117584722624470727199984394074444765591876351508669323597626799599217382604482523958593429422077925142478342511231805051060365786432461326702928426213428051869682069039250896572976240241816644043285896725011811115267288013247424416467599901072821007638183386458883009091272947820897063182540968762646338605409245295184121568068014710566639489019714989367697178031665188384748465263994025678787063132303508375953449141786298474080662910925893595924473756586288249463474754772265188190125894058733085951791432651151709216029623838961082501685339879805696765986173997732521450441874338997824837961263510016566922414997861195724158142525973425343148808860305957073946165010192002578282920196675899448695700582947680065320087164487548400368567219909647629960256519447501070742432860702416128577389575071771015370145196655851385985457767079329552501439901129635412914264442484825796982700045540886032695237516874790667359041458428573734552077193389938006649340397217164876769712718240918306587757007738209954497154793672257906153931765961156654353074333377103021)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [25475914766627096899854511486968843,25476548727336052450512877645112354,208709485287821148207919912448893035556,51629138010984988664683308189223382992175567418575238762243124,2436495720376259463445486314550,4161728521779618871,4594091676042732607,25477232090789476877842319741461575,4594091682484397128,3070311339341756365707754546378,319173093982479522598757651,128623920267084559830782240332973500826088066688281,80427705902265829152585056978344518940,11463960635314924756679916880545518154824459549,308308995857713406105330974,2436545287220325404174138811680,29856974723800044570508589390013730,2436545287220379449570032690566,2047308216412933740706906900600599051249035,249915553474037176991831218796113962381,2525699947904433569438149092750,422945295812478185084940161651032712417504385807039748573524043263]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 124237426216418312917805352029032204960381743836310230846869516621857709699504694054285471391494398751254557386736503019636857703913308598300699549869176612120704409978155485946551906370304291096041895240558619013935783292609092642714531171445190419415069433871869876956066440745158270487914274818400350266931244805271877757974695056560792304583759686704686645348689783410174664440554750051567976073327224460390895536295881615603527171014199936826004203526037345166416651310118222098913283492961374265307388212006179502372260066247792431451384522612969919524557289124549715122269102143127591718066947831340479869980691814182610465931667121694877072404127004350876125129468058171666884938762530738602811921896811345957630838032790177473239395124634107029743237610045944508323279418635568999369522881956468341008533339633248863883686743587679251667568423425353127364526642704687921641691297630940116292772821525727393287165791885280035240174825289048829012463039286193715146758901187679113348858843499302300974889155578430665672555195433403359253691659100097971205337588884966332605969163477104936965511226053697234283036869782481196173926413349834968724696658459364362511555810669366872598210802543042067209238717975422649323480179493719101129966009109563748891658030169216650359275059474518693853867401677200219239124453498415340788440030770269216833210568683528384593155873873390232077843977683873280868434249638031531693200624155418363386910505268266389675256069551034129800164691282850679076860267361948736320860715908063706710673570173486585774061101958959850748672505228276926048251606108637596351721161622049953796760164282520230014783367201102710672324408168754438823970421080858131601860869688348659685308286084599372337748092306675316142082593420549591246139393308378877905054875382325016237483569419133655164923902666693974320999089409866468527171354447391226210892713712214868749301293548880867720422412692234268054712710718566474736747630885464453960722196181179115508243839511328730335398621128647317408802549728890774086208895392340612508656983210680081876636781380858704346084168528255419441481290229099367610010374677089418353160222087750033140831260592324652579267610126880883392308523051448769142881768585250099160012730918641909013686291761665412731537067114554440583645301975275714207155351004867798594208878605437527202188384529711974620822301178756051854281243102734924986676014823077238827504565950799958063472143069171407496202086794366647926520410141681905379263011937552933082069471954907838125746913955618747367092801045176423108607631221350272190264379216934070015855199368364636651525977966533274552845081662535087055727824784902185120108007004128951919152616748164438178449017603247811781749618813837078257062633923729420769940816988190317310072562203893672000269608893945608)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [374784861645812063100151298,4594091650541495813,618760940735528172002861952811942383388698066465061960241423066741,1125519594525730044945767241855949309639208976781158013,19797949477422161223124238654187136,15255098234025443379198785412042460074949158646,57259990729454504126199,57112416776864827713272,297422907862720413247055655,4161728521779619624,3297002203311974186,11463770077189449031140377390765356364626044910,101210302447,93180676377967027874406986717901578271597706258422,3464772801216422364790865802017843766812976222817859583195607454885879,6302384989181499056192010230846926834817176586372259784703]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 241328136963962235972339508161413577642931025158474818510205142825354672555199999466427067364364960804215912407372200631213244495480143842946472526946095112130793763744116474337908535006412534277763627026985679265491696912972855884729469739336829295449428159307748303807527887354616198998950733933077557660536531294601780657517585524365304200563966405928940427779951124660318807338208174778581213871682908895657306970340096198143201559194585267966101133758820073005056584024030253941426178127724519508119679357792247346887273362586864869563020003696612867160623855012907597957248342876557963416339385980747509599197932897494297807909189782467811465289138886510767260776752240612928679982428719747637989988865339527860276638612319774318782197921743205128003306145607120923696677715326388537819587475219188070687348869062565631130793842167881513387083469584178312791772766236624385356122343423100326209194304529282760463852631045264514017147805990942838797840124243135353009073956161622820095800583991125349037327121424799842155449128345341478362624209292064627504000299983574475221545121675936638772583796451250834921929036522193629261945500271623537124846936598649127753040822755286709610043039936665065467292114796172088944005833534110970818714420864606993676423355467246951492715785878066906191979714662433904291646930974871767025870256115693613324733383777402462300645215999291309152327010706057940310045974398022904592883701247881713300418813535955223844173534150304386898632404776515560190027825201281670347819584880985990634210549505096628735817273888927153359312233298098450148047451187725254620596421713783359770732207977213725196261699354789471610197512870555867315319796727790295317251619138723103556501314170613931395500073014114705672221520004702493017439884856651587447109532046479178952008538829355707823691462720013653796497610541815119217114998088879953767640160720971229739699786263419315228361292271047441764989303234622414418540879585084388476003237684059522284096902757924161928574352634198464308555943025305528311877540627625039517025170687004240447901509077812233089411879367254517328017049333273333264754745375367778115673036189957082178228648337053978904880471180233089669080362319023088517022854016993840250397051770652468446242189213995924442009256269443128436220424546338410509321850354713540453326664033367890770598494870926305650157721836151320294845177025018976430241434354330008856969019026087814827297820173184907453544000235083161022000068715785273690445058859648362511318402416430087270731552842613185101835350597514200061802975163069235593349348933873386469007009351041717406134512614446764569313693697282074474721106854433601273137075380131959550893113446756277725217374214190462313082950004227396715032341867267271512616593243362839134299956548749541028566132)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [88860829709,1119225955967157794397414500367,1388510917471296101654011657336384988162329,769330817861167795007195511979626286012495114548980119,769330817861167794339092692037657161637828543393475057,763324407492544707931814151456815456692673050064628223]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 157473957038976860237781267672653600296388424062164150131916447460397294256257498674451182707483494623266982027987595102778562071251832021106908806594918100460273043902677442034690348880397278178237551108756282887896176233123114878251513336227729407025699301966594871545336604288687273238991564741838266553879498914450809731645784278671365909364485683870012253170851624340500086624931695064511938813540162988734128086175033359653714618038436975634505904008590087810423555081190509597935470679675507999762252722995476813498096100621345278578247780495240806921958060948375925908895166843870705046071316936237803674558085268084097085731708858008953782006576506202200294157878925346679760823346691285377198180451316815738008744092162831621274066893530088188730545267615152383125093863698245802151950642308513746944148524525898308263109453675062059468671652708082440764613369145918830519975876852652727955131896138197693741980042022427090046595770053757533759874032965360870588622903903053818534343051978939652569990248823084744820984790617040396544622852799547617335106572337144868074822400615244970050165757436964066124661037219757264267543060806715899092142357458789442051369060496402675421231259767816462733356362758045535099869694068819254431495414804689676734653949581731788582256750194128190275819721591074513326875284707875389124687416868018073378388073121786694139016689183961657152959078094749301823438797168836396502798994936444721744604087984874569347636287550167876771357591021201919627089686318264567665888736555488061006722258592452748633602432909631203778354205245461266118489104040533426791193571779362733870170265620777253769234577070899332121827964112768073697325181705875144945913350520834607778668339760155703409707899088045579522540945126501835597553245566667134652733909393157904643221043511706463870248599121784535585236997473061280715009536435458653153313980090374515574004319716309843814076583626661713906116318371323384386384366598727435171540957171664145063458638693411179681458205555353125574934789908569044403559650057514474133265812900715550922417883036914776326387396090321604928623563304871871945403599808678412422576678526001088718721339217749799918583341018685386405321546694599716138632430812668024134396567679686205622169850799231637226279625101339483278578751630505620868597229815997244839063874855487994009036123406954476497844231885975230667795374294806052768527935518998575696222288960211550560318562565132032430094878716023623968117202902821009605540245601869653428640147549761016902439539775155566199149136459411185462482424952554606051153605133201535262032856626215722644024199328978139115410337900455501882700598192327908926393838557384836441897316613704423787117183515591896190787391991602150488279092)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [113558530591,86178114187,24502240312974299003035039470791350,1399385995750665164933980381333708502117047,205376111140952781382079254139010951871,85080409565421719069190764119618366146,275159607235239617200023450577058015942,25962752021863400147132925538184016,1862188626145919499531634804951315160738710,2416735832134393053270315183061,16771559799884904872197227826864224297363942359,769333376737912980787087494842022932903790036754279390,9244767469006574647259707259741757062079528093654028037118,167502200899823163720375922911317994495]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 10282051862913411360066008559373212714398509641739862238576441811134889147881740458399791146414969254544247487304144646172598965117708439792420084075027230298655456179361048545299762657999506744982344996693275020491795824705933846325649419337489903780923875503565691754971394448164232777538909818309326467183851155197521916587917522095259890334254736947631059839464355543689470102031176865510062797870660756970996231329141089375995518568733734701407707097288048224492160195666473860820819423101187087654192028323772789800077448310806127674874515031765352822298869593214505464220735897927059054321010876590539078660899907298962111970974959642794903701873135659310518096096983862716570841973606065733464645692558441298500981667888014123825812987720153187272531478707962204876436063950253694379282585754080753857213904264030007231921726228886892237582322202845095292552366758299345445688073569207823839155818899442024055675103228463897557493698900064354868909945300109091880730711181180061327550385863225299368141341907041440229330701311931640301107976907969431596902127296474821587762245376482516993009010685645435098609789779466421673380682679155710181096955780697414133329179991123850482412818986147180694932663844697775869484296350313995327993442675206855030360988620803712670000209792663133351707226392256866928980105749843629825356833839123431874046324356689259608504904100942412442374046186670053463802128276386467996368038706392178281585252189235441221249557965405740914822168192741705268483899657256469698342634426034280925939701133526786163804625875632489238791540024452280822199563926541528272610444368372375569558712621333640885854718124546531309120088849946097415179062203211570306756551405589012036872986302492994427681853102783593506536268845602420006727281056806933478055396785776981130714282364241089487895559044400283568165719608864534685670281610948897516778200658297775282050968973056275612368174289565008271116683163299929370072872954780609649644873606908254552008968612027869442240202022966428619620021991023953116925466361252428093095643137693322517507043786703999884516238931127086590180552657435651369248150696279027749396607072338518142228460285603572618773234777973915920009203674215270614902276687315651204417430578370048149099432663884747065618236162243167628676230473254327662905693563780540032384869607589519265999351616394260017531083003853437465848794766493745532840776358001615106111959433780663186546913286202377290320041869971187592338222198159127774582685290541574732156494181219449428008867752273014903007322381519335445022875289510992682640321375105890365356770381167106628022345989829787075583799378928933095233716584481101057410445773328991760277000164731906622690329085219787154775780517913836309707507698232898955035571465362851410974434574977728973525374079596)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [102284241972,85080734083981416368874858088590912569,4110115682525797128192438840379,508035311676535,15254164765870804592639212438301927,102284438807,26043881732822706617713087550500120,29938104376723827339110959797415195,93912453352193334351038414298109753184781747006860,4594091650541366670,25151356629111296455078831629249935,3763646032554925964267913391508,4540037459091041686,310731570476069007532666264,9244782433320902761383308498219839129176605553544857562551,37634799062920428170692,393664356036037,6302358059918686337099615839634502355936612634159740268025,137392617880609946222278665185444075279011240390143]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3080264028602549678015281196904408281978461573941605828893118672734628670074843340121163915945590097657021107771412690734983943303453827638036904750389318291748881841248990264051580635100555143412685895874758877347349584271604062771677684300446796970450970748183273581542271633647473309472239579282707226988334621109183584686868266816200287247901349695845363637798870621449748581155296361212415408882120307096954478934874704243164994043049094998897979715456737144104634578160115784686676076965966577765491843524800466733654170211186928351363262691274242165674492550882193941422102112885572787054301349780343693716237647430466013461136756820833793052346955250738827452569449746058718662755855889526290864944141642982521211750834871977940728116548173348393186938661947855145171932710025011654029544879715918391798132951124055452342878451471842354401788070139400725771333009175216767023919446723551129572877845142582830851308780848210985549240439280921859899639677847920504196187076056727843590661779416952015485638144345150140758323222074055438870154892993389049955156486951235260179589298442812408723841555761243933307008064917997357017472395386574057017926047437337341597910404323491454617948159669891860434380352877847001204584841553937441817775972939400970328112504506614798774607846069068729759977467231622595059180424237937407829056391182058510976927626798397545962030527870531503718621792973616650178546957428771546115017285590984712359440767917296527055492123643636778119728731050159953387760620007563682725011248854490309782024389510908281433541558427373959155346790281965102184329498482874716450802383979809820859618741877024444291680210755475340212985472854077328643654449313977690713666564732182070127979008711137224603077030863782170299510686369791396632198359858217978508730022728105528315960435999953199254217825318201829173538614358371732754657714508038126063670093036169724518712860583964133283367544150881184911207960527209148545574323611490336340691822833937665474774222096710959354970047148325508651021197419349633803875647741124368783432930497589050163212371855232959304479574418224055704703936114560370387687190912501090225720646367773789359722946119648553105048635732410778193396127825216756530877008013745560510400911100264726357595086135672985463309186772446369597864407421504450156087194069993478602567281050322938689945139266193089128217986184893637816451667857263385311065817885126704799763825283937835377646739415484021596263943343932443725193016832581765890549173659670376359018695964286226138115123529969530210651953376277984652104324479216477971883500359741869855863306592149219898984409140968033055366719678608306465181497382844665821194467154847886347838365313357164179023238400366260804933667456134953763427855224995005895569157586646862756956466682225259296914938877)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [116243082760,2416686261896018120989584469572,108189167173,36157798311423624588928,114097172267,170823485809355381266618610858365202256,1372184012270967280874837172089093773995867,3783299521305122776650426036061,19959772941322316947979109538443115,139584379366319605018472576886918203360150865817454,3783299521305122741461758979952,4486009690011676529,33589928442902789144187557320765305,28383297410205239042481691268297361181055974237569800984533880365240463229,297430878405752606573145982,2436525944407211570102243241856,3644709474417733119098649587585,1119215073272697198016157265795,295012731510465797989478276,301056916103073189237763975,30993433484731068329155527873441678,3477198975971045263,128285998612079783930423636205862563743,13827670832346499355112106696472461363037941664,170825676378995801714629458194121273251,232515972734892147056553871717325711466207826261376293618398838862036402614269,4090308651047897049636741787647]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 72133931549489047741219504150507408373517194777934952187992558770185051405847824802454111357268510446030870576439013508383905962371872499358566990583091565016490698267428950086553397187041250455991860624346321450459230851076068037679924148081733039372559671532965724612429720102768627218390900826365430673047175173479417460275032738086287319233703961810040229609063863171057893953495001132042401999859118856289481890702682436753217149656978431974144859715527586041533724344125729960316477693183198740112564319524573439244690570542461913299902947056818844450169018714869712822930750922434280384681688193077135504073493532329380444506031840838568312632750794437996583441149949553059398625826203962272654080144651530166143783295156961968980391593025303564410935280925199766299738413949854582647438927611346765396540774573068302074638093620171533080539810461065898542600865636421083708331561549503520808734485384136416717661802177260514979751627829337034097269871678198313010930742736296707495536736313218221525629954981549311395652060908903075793270218070791226722499593866083498472458994381076610287429214432950354596484850260251523011914086938832371700552418646799904731187055848918998755926636369794899986790192823280574784004432321555560354726053970693329940606114219957284768597329424030467444744130665364465216536588863734223178042073163577084510757830604006747352554576739172266888090669195386453901583784880683627399933949006532204763122546148397783890645982156912460622793316329007217535300019319899110181488584189255581562945423880020227130001000729798078985935200910358578887850819196310622288978037111831653787369681574716285149313554087365901269046119439170011893577457325697337365014038787870751539806686467899161446213274546088855877918157822319917569924662031175449292158421996559268826147891801935536077924870745828915487479138736659736882415134248358777639192150933899052922049657218708717503345476498440715469865080731891654952693494871369239694687661825268717620989516308118493352594057158971950036169905854032915894570350174946981154280290611088123698074246066495913412831543198216341036397015961518504371552338377941343083752959594644010167889089198379691082210716980778439416348359195597868882992878422798051732221503324570640141232593883302537407820270132703640864973888315310912293125530784836288199176893079294467268277862687106138362940653314685974780938338122212951401635927749865495963409699774195122136630608766904671389054564119544167921154457049270149665340594247015276860668551342029456813700293103507878241305431873875304542394655480573840491317215739593586639584440956833198334178922962249764068257010488894470014163503454284135586227813930643041955046124885619629050590834009724747356186569212618162702912754151917065121923629992948749472408199125395476223723756594253937667107374078367229)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1165253115764071804393494809728187919741053,9024255683240382517058891347349312962761341824216674840714,167502525477800362327216208234809536652,92816327200402456211434846238802585491787050561687,167503093424890599385280950127148839077,139584379366319605018472576886918203360150865817769,2416686261896018050609565053114,1119225955967157794395803693308,128285999206293421967499262680810205448,114094944529,11463966103096638821260041515064234860030112139,275170398715242334524047754395171336589,370938723545171805569246619412827845333249057264294511246094994103395732435360,84415876667405124492317482042158133673,90989093347262162948707849973649791823838400688560,297430878405763610013020593,1867720094186539228259909948569170878994301055671255974869327224610119241516364228,2831217924779689467877209008259216807007909446617431788397565210806170835595309522,19960188887965410424516129058173400,3464767859077780628393916301304277285430972314578429951250813756551670,23193337258793901873894805548928667224602569633432948152086498157040174777544494592511]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 3266820826535014658739193935268986556014495654217879090715227816642318440420223240531380497369391170927961412348681242790902049967478129632547713240781496973776310494509333671407963453716244641175628064498126747356935106241357248497473883436114587159689396240468464620636363988830676476597212961630073693840031068602573199555112272521367841966811217620184823105900575571357622241496075816206483832307253717248450429855523731507273973321013549496550653555946495457569032340939264386899073719065503201735358275888818714740754838122034147360507168658872695860775392747355463498637187890369620424182511541245235154816080398483143384276224750181250274956598271571578502773209815851350245354744820976612033970945619590517919367519900515152523119421423624530968642035248518700087369835611036789380454978657690900789436382127008248950484857780704697388601657381273966373051672905449902318044083524024158899254654278499621657551529778743834843812409752231459769856346423682578081038472398216953330165136794751602485881742893198453585360772428887766092040950755380105451051011859157059561623229050647232653444473152088615146348312932982378279800425410119400937244362067556457277346748755579711489425702320332732103425477937070068322307019786461408158117117269623834180132987075799856194400475429999343832321159491039351268713790033371199651434671098396670028016782501516791390957565733851173926418124759018107328073989914761584547205189674414044759835759279612260627619698440648778680796951311377970790061664517407932137019179505940344247003370644587202938364404300626433466807521712813829523157231695069466816786174628330997680124236499272175722249006722827991003176051473523049777026765654310353316736226378257585400156905066292004540109354264121997162094135066184660676046262640795724656535957513264465100935328594864015816034419647970202842263709161389613454148839099686518940398717035311098570024659326100530651221314520898014942839270589062870622198005860569217290661866377603895145422793354807533185956212827327890328729760223842643718639887175862726449256034108213013890808543814392403982988222968677555977690546746812100396463257584275742171543528842270027744498013174659730106854345661980266538116967108745105496326120632913403206903004820350781512736056187363106402460911516057032352878182173007600988946012873631345801127823415341429360849552503703131143621205591318934112249729840435190144638830904634409997347925751485570514736189906571702369047743124843870042259885050838299480710025248379270987456579219399296586439872862672552529661077206086782151642418325737871110603746060458111449648528193280822020680000564016587727005878975142293277189435905519791991378956507809455931652878683753551153995270806514111012885103251772464662960845842311004694877018979449423908727539720653647237093583651749939209451408594301)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1306842482686674560739834924410255950459434,30830530399284500783604893213962805,13827801532682143024047942046662374452480258709,3179184782133857195900167729900,2476109802076023400422259471085,2476109800747713465601858876144,769333742113322313512817432030747843137510721552036682,1143477796072877626981681989239837592282269263278846895,5665059031234130665423914714329628195502863325,769333742113322313512817432030746514503556449705571324,51629113479083715226456416377844103953856289313409672930571263]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1379833301497816857725366527756794798215108571717676672019871647048636508345744219126492916351474092742546171264604891600169346296478715300854851031813637745563199476491349164408744799618664229012926041281602577126494926354623253373140690389537549730689770179216691871855495220656102179620048151043720074637490007974688187408352750973612311119896559616803958754546918796493826499253792910580408056270932429830131576194179989078937838421633432958657638879201656147293919643910027259134671335326079561009138978994929102892185764187243968536892421136000196011477751361523829910313731448320840015571944458491322718901231059174804576562805512202477131894633450247635439044114444062843849632825813472753415915596060486945789692579528132709889268508092664533951631271948715437103915335330044358916319389426607733643039542385565199271147733146238365064045697578469875779705523175713782143894165421322303067895527238894744918417095823962035929765827065558944898661394404224048173854999076512756527484006516927974655687706129806443885511023322592297943109011708478804437411954036128198737795867915641699512177938168386338798449231429983295700494883487255896167583087701704939320712371754123628385290016358553208772519495757294553120951882930451113838740327987646267701659354924705984610251779547648066748957397642583727261232723991189608376948860329065400935037034447296977952323004802909773122740995264704280665778652933729191478979971498645248808321869181877250986247043432452609377267228386471200290710790271544893156755881579908428180217808263635229153074032784846251088208600977551446536638838146034865093564893742937698344662775063550427404871519085424817672889918722442371797094982872713384970990263294899848312272983439369284375787761040750131178511288631795414581335422836107511274047329529648384090486635316200791588715420938058790078681356708945322123039777130056706970932956489129056015160801811479429406820823532533461351928332009166380549435434661849913090764089928521218919613257547487025603581564555097299586995983582554855253620155992747783401095787121157818466592908048680472830222726820165227617017804817480060859816516506988804762159256749389058498845862677396451435662840894947914802496306745376030303367943119042655059557870052896019554285464422677100014247599199885027105056572298776573458894120636403674046191428045774995413596531155963767160855713548251237642098046725619235973237571810629022285249097186816403245017627344646182413683766979375624904213631631994242285681866367735431872701178259217322986810701362579420055233723985731722712834711022721929098087451496488621836021308794615086089556712525709026480531910085090865296029791068530330869396589938257260260273204999343920296834043155402757312891361886170073141657)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3070293205454462146271476528204,253892933046530586921427729203942372438,39109007160439287985297,8600633083084024581014113005089938,696982703006201152764478089066827624723816,11463966103096638821250370108507317826632463796,297422907862856753225905596,1399409258376693619439231573687724343211454,72217834944,10304583255039891482117840882284012,297430878405763592832497135,3179184782133857213492353775088,696982703330798934585419080196373282272755,127827432806472211361545844169581823680325923658661869343986594460673402206442068882404862,3260951416867010047]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 4435358163028429019129730210137159426072539460469950234191140749683816503620866395211951806447432604019862015745805277946071975116773976505355126166206083507403857394907453446060706272954950023749392808865114733749781963741874981039272028360836983771937544735195229790578520597401958959292180401282318201051188606949175253317138464469450503255977600048457817492944053592086697283736452733635069243151984780803496084548063393210424658081691117653994068509426976670527956552985878007261399316489982648065777419602766793341529820753558703615199240163813770674175119904766724676306790184329371094496475617873582517936945008319622607050252119957582194097864937010347298264185245911588406028653224287685873586308888605877240232381846377568889044212465278572824770213454996856577152390692222904211010590192877090939611046881312446140498827146211524048458929304394409279527005731009632038769489641572270508518949212667963356167677746021375648784807877418641299484987586670567725524065656030868016550050914691308819071226469254665727111159130003420519195265141860209777870011154617841985646688514877856542855888575535283103106997599758535830616974139614614738320348814576486699361422521892784139461146108898787289843041805941977602832290493546114428261581679858975211574679282337118271163796844948719413774577042251819486794610909130123282072237063251127305640996459822916304948544178483469609638572687903996857324307040844185976521769729002684161729666089594534176899359003759885638785952601622773739514550427207460379931825784263621912727647378179229660719994713897075086126208089939491394552019769081275494449998021496101623757936486039462917260124886258468484003228154387740989884435440093423670383722707711320951954638149265562933086865353480045687509626891095425690327173802007853778342005962397678583108151243791014477845099658266027147241006473391909006601859818944136960411163214221634139054789444539511969223744532164223553087767404110451959160958955479750368814716619283500720719670690186645340016321401664493385374831163145407093527119543671427857069053172797990748374050847618203234710158899905632579446901114539526744539410372390420767022670544831599564444615429658054391619762511491715383478115659334413462984223364666685078291614732408610230136602175577175145881307466000461126194807754822652844551294869755137113571652443679324668589819519550649819180182591234067304317862948172480956173623737472978874873655235348238710009605994450524109954465733984593935638302350443705200057284529942524288202134505986676370110358675825994021203880303999946409259441224958073803959873879964980030702776084763304571584239632628534303377335106848768225987425921772044792845552912850174891002701225792748519056094936510522960569262012793002634853671323177469)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [393664356103720,409780054101416315739463857463011981631360812354769215220209137203,2270637118835467033053346847360646089356883,25151356629110853607109273890436898,28884409418483708022974880880408484,9736121175700384762275386838562728,232516856185384482915844771259467875426490643505188325036304472362955201492991]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 146762466170161174679837055855924349671986822488690237753740710890597437066575543525614990481205639166694622995646742686632297008708922482790662935910407539539826679462986550915937418333934972691777556651456322823702378615663272162211999411560849796039576469586791700632894488206148572131613051983958319513101856671127849196088024897831554227102448194875616377987557782049758254262799453317866405440719498512833094292600203108369219480789148065619746066070573663868947716711491646242159321655704526653343292143934854854688357992595382130130714668769441529099774346702685656945172368952602147635145756954243912228003627201258583241831537366559625905500148120096921830746907090515302067714706686196464945271429352841408030647006307298302441828397383805244125901020067785267636255534587947674490349359857978790912696609715727030693182193823207537901387086977007831195386847389306241037949975974800847445974179398931808616458816178035560849065409952581918786322900492218430239631751545989159145811018991184898217476744561225779584381925992369435628006307464394848403501437271881879034178669245120842186657946698462232194873784742829168587513721440815929866286972813123919148598637080601823506480170224109530504186898673662279032735391767088250500153203852509312001756984184380459801851062290174619373172387251435672149528623663087119792905302541000408500359213338182488164601750486503717273151313342822882234163401431359522234115487981517246063358533215816876083087594918434989093781500919051618932055909634544641636999768287159592147875198051446219941542209821281230296266335011914573267511445051956163805112236956052064706457758119513290337976912859591343282557303860476279295202217497702567000783084721859770813376849442015602135609577590463671529050504111685362578096275380046340283453757187027922742129010669302779184627255288975641686577586351199695825016074061049181966427846640410165852843559516233531476039477490872148899682698658389197284397582556362584304455263542262883788448585557489572997324180484960060081932193738706515027766233689720229046326555714710565508193244572210037954723103561757863874740446532229569276362766813868688217180834015279722039825375623496822018032085961118299790754917985170435034316160418216888225023654300992413142397447692852982191808412990751820185234349065175436150454302329065085024953206354261832481472749085054955657973221031036941556555791209784074161813620279806301463314206797752122742637652047660302867611812880094596459292955917915524835200740241019165448637872305972670170586544634088402430513474375577860663690686855252617516302399599499388857241244923160263923528985903111390001994116878714566968031314910394757424821452359884484874020201047114286125633448768260300618119060032327881)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [11463966103096638821251579034326932455807170568,4288366958481865786329352321034,16949584598026815446961908699391591464616507485,376077273348384,11463966103096638821203218459767485136585013663,11463966103097206798075346626570464102561790373,5665059031234130665423914714311613796993382822,3410844678550155931666640108986209635653045618796695323411760890689960,769333742113322313512817174539218343144459270687734212,2476107384224149959793493752261,228897911657941194480588925781156696536764665226373605292032462903201588853200,51629113470094019725680676469404600090857521995772104499706367]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 20603793377937647805578956866862998805054056095821136042532408092568024201465995252586946453850009878811457323480984410018808106692041329019042875963547784675785747669733925815567050303448291916067348776448326832024122097193993653952307095261722641573308995914433894498459149421640690940040984177115407622830591430554264191151519775061782640681639028510378296998745752266641442803430977129140823694920595157342229586118337106908733181207333601706248117579335193474389937294320337973631762445438044624184062728816847160336362867488872929053785764682885893206193334027447556574928845315809679534063169381212232970942633509973614737283731819498672299009048433428343613195182170867700122825876745710886617187105078762006968601915417239215453337985054874019160132593126461111318790528254007527808746870061539285659382971673236208427046775232553245292110952298729253434495407784793591724187536630582703870488066435848666564275798714746903521079591763420121135956586412379785484503212183385054491641684155049046697195464816111360709218312845461468728566558388890067919183965256415716586831169005781135481381084756125085999447235733256904206813019364738371424926424150697558898188900438609728431470947066372407362926369482661814713749838644200969407026727326202517797846141638053340531327593385664301348892164539555014898853973295061221039882676808872255122816242202583829045142303155881791349772868120343548646648630484733684527769618534214374216221040730578217417078609554930776396911648149952073867151896983595364684814540170406904872894246075949729262234809516249159717205397899654605838383336638896169448109760596281971152033681163264967016653626073772932854672875075940908652508336726250077326794923857498444700718004907087479718227150433437834745466541505404985144861411654859715389972155773725990575246600556982606146599207070330418655777986855230137075649263332733158411686751678237229478417110707816240825878297481187496000268290260714290286882649287221594172148590721474983333081294373459414069981956769020389067781347425955940840394442258524388946005938462953004384548809173060245484014179202230832443695576423747235828582027907953103899923426360546652684143857599423213619552860924753056512872424016819615952422736486872986120420387850873016881786134271686002145538097059755979664692765400560080700620881003337383890846603439751215312845625595140276707873653037130370106000901325118690968556528635315397576351575428207507209624534471227771858271502102472144728369636239767839950988170440232500847913874983103671738351634717180283265213167960657669725514251882353908818423524759060385131619004595180073423984463799478025338892319281383634581344997457963462699506082955761496571393001571782714636029990302410096872829090287150705692054641456124460458082746500605)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [404832491332600835489793676550120404056382356462520970574862039630,1399409924694413918603908341202823591410420,9898935108905744071087423971834613,112484334326,631635856185367139739608831080037912558329,265991427100934532141824762,3070196483124643542324197964547,3464767862894650862240087635530231988022234237888514002122182822902542,102284049167,115170392848,1399404605510731556928564904133770830330643,106041293588,108808341820198209905572630,3070196483567473486485089401623,459410703171527897864092479,459410703171552091414870849,459410703171527889273862979,11463922528343912894598916043471553209480690558,3050406367162404153156858985344,10152019788764208501736003715594872299270504206140729375618,111411248003,86177921924,4594197249559837573,1399409260080416026145971889299293451238280,2525698738978613970200258132874,85080734004733911041514707424098827150,960849642022630417811289494383541572701165391170124704,1101573255484547290104166284119416643460873092767169445,1747773322424286366500022733507257425116107,763324044481128702454438277995008584620408340848491492,13818213301937948668848308963735564694236388755336495257863479532080149327143950810070024015231999]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 68503637342260382636407133231235073992746516635998873243627537756466880433702824308761672162394760681911816566875544284264613153872614809966088213091752027727633810504856097121973549168784396537654724551951704629152698458448396372372337854680891887253600993212307142581882067084447535231938860446095626973529756902664729841202541078465402922032932247207255508618206267566264398078708932648371319962757025035663082250517746497767691317844325444208845511816349569353685017420427187425896222424750011782480804695875001140061084074265851623826022623599087552288930095822414857450580511275362987136692740987237143173314869069813183660841107824458083985383871797838172627899559782281793871645192158568569364863870575956746638943988456328902089743877968691991226857034103183136652538026252174357057471102219309320490751618483431218059790989972044447876899200971013766130815605574698820138326780580530237377980391754887204586844522930052589310869645176843362796607297792719156312377661658241184642272587256958326315449371323931775149093183265607170860904415326227135443332970145382726574080427349648234967529248304782910043258553991376592435504406004211973557566591285545842064655587180806260344158175486559667120120313832822109294589648247262804825740116608868545365741987146712083815961697940483789675996997237526645634252532642964937571583136153057307894139780626347905318992055383785432711573797910054305446491335233804044417298464945256422563912893135913563819909707555797294432198534699415778850611485717152147129594793192817877185184331530328184005805970776553828013958475080431732811954086647338691820283004153718808298252615674357805952569697919213243296397386511452098291268689611157495882216374430279306249898987876725785068860504083408261040261038051599518924836751034984339468394178500912844533264701327619959964506903131858416709106823886339015150007748502804475671412153836803578891078730958014028100355321273811356194749610383104547390540866494613706725732723345460265963046708615155549390959778442972850120665275880300081475516433297311279944276557107253867851718734303323347972786273347165753322122513966077378557110108120353936531599071832415145921593471849896493500869181301317492768899525418817100542826136971225041296434276969126961866763865207138530859746260473917243064418792330454860633590686426959515352778714327869186095095276105705408036857964072086750377942477369491790501968266185530544220446608219171294781720077010687695403415776685294599157624009409443418245720447369635363552013210026136886878289673536090865157961649105438654834708881587276269675125523498234135827131371514662748807329344421097957388724173709858597368424324647713292731513087261994409859124919833932006524899707508361384520500959244316661768552679378042813435958138275130970287712458077909708329320535127576947849446011747098657)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [107114839056,9024097091318920505649698689729655603434688421993039543337,1399404605510731547257158347216737432681683,72754707668,113023106266,696981374102783361978372308610254248525020,135204155827133928973630319557056680825087407504606,83085918475215906520611185223248297186,85080734004733915321735863648983727333,1399404605510731556928564904133770830331112,3109854085711353904159242665281,85080734004727866412452671871337381210,615303635695855944480395985720901754666336,4558058452253818209,5575801601938799057626507395550368768130530682,3387117599499919468162947464588,422941478648065051595744670113224402920556120181516094923865505180,2243224448661281755179720584708045443448227,117291082197406898147231974490359556909034382998961,15255049193482736258607201758873066147771563445,4594091680337706422,2416681423240629899992465554876,1047163324379425912972883590068814209116378669616359793890130748545217390290905784618958896634,343793105908971562998055681878696798817389686552912869293638043977698392751615]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 11739262658173964795830925019076156814548674780875690109149986910438649265429859351780239508819569196651386139560138410883823797356509896079851446845073107040582944461970285006101150169290330512818680007817168738325959002595852000142108750175612950386824248971125270985331622163899560511896236428669962087073298823420748592326677045921597266886565765328062762386922309133671563258518560471588799046202193206030665663138462024327224379216990605509971661409710149034625474833853014363431825020979830845615547370695066598724212465727617434779001837595034421770354549733865451378693541025783939850734165019331085119443070140183965987257043103987823948205709403953904173677455003769537457812797457371518783413369933557699882803548682300657485655468031569915065885791298782805582540671766682746328332280453654155648777335577084017907061911815117419309922219209258168576647430688169505973984420467677017379910630464500145522107421994157696523974699802570417950844244334039323330473107875963567731439122234589963127743084576362770010686993505503918351118043223433609649399566377574013039916261843004130842840692309551169957214915558312282381733127804339330406543708119139634048052010385152656858921922312844925199985450188341531817894505128416618128685750618855572174632783110547696112185172708011910217981871220318026947982637173546183809532652402420651756080702847663559796733236606317486124368188459774368008006060252127139512828669801871988358474828051733444780542215297050529960850099622180258318560453749373077876063750562832733089756086500190668952563285719339405840340373939900028929432070500508770708816374392854066053527116819865926887352489539949263959559887915334713566076983782595507924140184210619859232924764258602072348391470983473687704324867337614113118093283982783952187305982996938766780610142734891617384525939254273301692844363917098599537375028388386439952584758513094629297986867190266829738817547788828434819210049069605158442243962283996089897235618225677874926788786048704020463230461022237539454058962557002613912222979578474761653527433852731462183689215392296621334796045420858976940524595203721260067647839539318841203552686295241097055751630909738863818563394545094964364825493048118662972257549664461444441782030466055734809425497511912109187253490416373729486554563114574263290619411243908607677603726131143741949726304327244901917178450005192414210386512809543819619292557875800862434992612955859058403052909821461504560648394511869551014521367347160789059632818704353349431826962196764864390917682936253186111878534006406998648714077831800446662520203364849842592534704727845240397002838556106767049014526109529017271838181043490336521959638560834070610055841462680182404829414132825404611197583783702594429290016927318714305367332279854659438629541317718213468232109868295361088283568676256151841541885)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93912453493755452992302157648457296077371538325035,85080734004733911041550745017210814059,6302358059918686576694957950070484192366956073515845336741,4327494384167600080026573871506261904475402370472720198934152372207325,2436495720376259463444412579550,111947726647,93912453493764758156378191368100055441300396621721,93912453493755452991856459335925535032337387995134,4125695326177279999]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 978357619232704518868205499046663125935804741939328941757668582839431802439173026901573059493333451044594115388962084083448151295741509739161010079131206094017792041238386849614663135191310128679399074877806183527743937024459512288357453713087463812662497387342633870412121915807268232517604135925601949153588062192278169879193598524793966060646806816196812346091178053136414204408160566683412731442163633361887996601767011827500176817016057938987913478735617100942320976353917861394324323400346599523529881246322342992471778680585186169903860763362828923893831576229201880371594243917094807597231900797008457151154892996408941003999657397283509682938991978311801150939417428479909762605241811377767501894372888826544989549754755466114429464484178509891743268561933173453741509982182482564287096792678875097947983365535991048120450695828562374839205847637114168558490723274939475652373265868869898150773836743494270866255646950084011551433060969642057426717510279889810603682041751723522863773914096455478625326526865294884467118550465991548728300824347666507837737184362077182542594286888646788717997878811544125433660910411011230323783274008886656692329753357202697877239929558992575777366325020178769289855236085833686384814596271041000953492007492268763841821190880792555234115444450222123548887602716230355834160998428214927895222142101384512104815273948173756739638457549865284920328916019931695769811678837206045576003081254602994477596052767046155040174429131419540373940363791390134444769044811321693793383137627948822822672763019768539150477293810662860904523787553863503899711226363783487530317186068896484459327280549527249294785200974642783847178082264255720518840382754187938147497949642772930067451431773894411418974534085015911546826113673778504274014473899843863734865150135628879990885939446499371010577698005113330455275326501670324478433122216883982015372491561257928042702373359937918739458744144733708713367530910907191311278275132349408159803608515184915040407964741636940405560950272070997371606962866638071869471964949729083608814113624772435092878153185685935608689223868278523843432597004788767933104071093982277981417806816884947919240941572409603749023560236175287190108074182538293688605037517258507998561589391567647417978174113966032681456941746141364585834755370938123249400454202084376532645752706558951167533326093700820259380917648065296263141157036011494292039657652484011262902838272256087929769459442459422431597497952177013509090003455407750216807965506613885124105043660725253690398476424889815188254266672134877453766711440795120120289209086763174251792568812565145373839314083770408691688698401211224872409806491724758693802176599173652454783347017759657726420981116)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [567391755518079,108189106450,20852476295087326670600416158728467,3279003203606331669,9817726239907819556344849301520663,20284846099372637051291845802934552,34831632655246777532698,25962752021863695222973909487763740,3981522957050462493,3733781910583041524623104557343,3440877671008911650,85080896402660028639841881043818791205,302259202013680962824388903,25962752060549764298605005357629736,102820987177,2476109802223759500195002761518,46773628239753619989043458146156486531266333032773,25962752060549764298616001279213894,57850286539813209784647,3179184781838709303914417504584,3477194576313598281,4558164037853528447,25962752060549764298607202233401729,23204037333234136150493706547184006,30830530399284500837729454212956551,302259202175821545871065480,2476113429001218344082526880138,3763571070004524796694849012107,3114405127674331008090423922700724794130872431336231977356,42185199317174211061980800560624610937387169163604707438668506826762240442,2080011867345974157466462842796447872041406,302259201437125628630385089,85080896432399607639446655659763581379,20852694181006315004728786832474565,8430699894967299388165083233594256495692464586,3387146614605051960194824257996,16950243347468194115653557255138048141103120847,114741705656808581752764157055650083207239662289361,152007945772857442984475133914417482723233639612891,4053725705953755612,56965455423790133952989,9087004830548429895833728833831393,3783299521305176830842949812706,25962752021863695313052503131996643,25475964287855740921818967542940134,2476109802223759500194465563111,302259201436973890924397032,3109852876785534289526578069994,78660092395,113023042028,237952014833262274298182202184164393455,3152887019799790064,696982703574227486887171118535298458206706,16815458861065705349108223685051515636670185983]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 30560147668539326627077353210097119765849975872645560883616795286006773136435958281994027738781847202932853229794394541905363673055530917939161624420971778318999549633083310245649326070356451010327664972942391607558361765634697944079257782847037768297469848748620377447313336320480867128574488814379618047831628415179626257356778708142327438108460085107931644471174675661251340360353815762744413840520084477120462968965444840841730513562320283260270148159041910542864564219216841230821684275318494114675812654607460650495280649959453066453400927597920898510507812737235487544305614898133825271791122323494298591819966046337254816645285943031480919857574604563048988388292709354400810211014005301718791551188635040518465989582121442995234215033660900336074346236732212230553540221308882489588080508032785613107321430818061716090556643546204940350209188871716579041437597213598326572141208743205418475275014609781692948888560607278588691164958950814165391028601216063002237406719193443341594833676650005533264397522868352691573886103967101328588735713969290671017218021052117773681591080574926603407587181094823733322817854163195461614286411859999194910296768978720929743642972408990779161658202026912048048245571741395394159085970484235982697222317518490438131268311745007840444625841489867934894632692025970321514812302000834107277342386910312862707626824802101764488726330727247329473141417423128027162063831461284272164706973976102395174496355293696465884932354728707557194300459041101054068981014932370214695973257761856812693018662641061931968391354858982844854764604070649490174569396842106746938942124755560299676571530851289070448414883290486362879041840102158809528574115464636324019088825602821968522775821945583393557967647794233403390913238150927099361857631254499882315822828053187012778155733601196919748519194524128346874602956821927033159430533639830234680636268660813402860526943056365958955298696909777287373411784832191559592659360181505912474163164686672877267547989646822889676582354540930580499842705298158809477929617274156107889332613408215302462711890734569365142831830505802973279981092132124535891599535994076595019559834034009862452101644098876770927294638219139068538630930181750177869968100502697139831194125255246575388568009603147205062616263051178416205308062785641007712918782719162411815700370807753134062948455404488086311656228281515477525941249453621442128122599299476412049635100673485248596327979763414416028769600691715630979356301619061659304907638204246188638540247436589057124083934011360040003793113762274933101292898113095659833105822936199479794722225879328828949272394378108572366667940437329765425061403523897859049102237988239639996261698885999371094234654912698149879354439641416580176835240598947120381453048696407889338779684115895833959311298427003466242211621783329088910682586445247367870159007806355571643841519517143570310519614005628718741049821608527240063328820253676679045703625887606770975540797423024065137590)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3773396000105323967916475695616,3070233963514508496958359454209,33207742581858219573763,374779844185467209630335492,3763492480381246578309720883718,25151356648454109460826506562880007,1099418915043443793822948606472,9006469462597277129992961671119371,25962128096456822802563098969948685,115708248590,25475964356764069755843485191029263,35569520432581857264145,4630195248981492242,302267467199971058545213971,120899075936034176599933461,120899075990083970003452438,5709682305685904842409565089494804263347339801,4594091676043067930,30506011840789780536692826153140763,609138569200157,101554786866472840134738462,2416686261896018120991195087391,295012731618618168333976096,27747594227542962059704984366957095,254557546984997085940683361704951366191,20852803089499247696010594343633466,1399407930446702702754201094939705029345954,126291913823764885671706361947404288690,3369077396246774462,1881896165367401639212330435266,93912676359645319414009690400474491926426664485655,30992789678531565876379086517945113,302259497341694940752462619,3369068598006268733,2972734208815285061,1227287606038484900985353596235271922136045705466987376,287758586387072642670773106,2476109800747281267380511753076,2416686261895964053599159993205,2476109800747281267381585757053,276871759909884336914482058,559785095598262838849893139228559049096801204408140694,255110356602387749488477123,301058541308290045415539652,287758586387105640099300293,280504883805360293988746182,287758586387105640100348871,287758438723048069036983240,255110504176344731574191049,255110504176208392132346826,168831428895608079888427720915545179083,2357317127804789675433737372620,255110504176344732111193037,287757700583040547118334928,170822917664249147258801111231555879897,17038738568856073429723649620943569412069213168,1911606726310196729210108199921,378174182255008922441271917379779021521418224465229326862109312362787228075007]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 173944590975495310041757584415188765045688954599679781573347877784150759452184583650471581880797097640242303108309889390721680269159617200964459689167576925753719418048529937433339488036032681740242048284592340374768871583109900233216254166619345456462771188626290181709776359517731431916577316051103193921177911909592568864593522964314358852258611417839838416218115431239660797348151221979550741558203402003713039841790905229312690494355244562675542085579157823732078156529528314616984225339938612832442542825696388911142110638621885975968731484051905195584189978512786185281408381413154534083514277633058011169276268039848215819527616498450940310463273778860847326152015111624738672803195137007536727669317192611663008777988794359138161583408289920884270103793396388092842969262877097411533931567304766100827527449474214705721315285396120700916528760305502609569653285018369410848202057148960597398047515959902265683514904444712576963648783648112528929502376188160620151106697902058999280371467544341455192504127643283432120800384463193980598584890691956738210075531141142979546555103333043892138529451225974280428424075974337091771449276775353961713368565544561894161753044509424597771314705334416590068114711178634053532702028713671501452386742902607692118522714800426375320523619548310653121145129750365743348676251000669182849814992373443240283806630727322993524737674565657526934099928556960897508425671681119003815804288613334111052369111539704752716797300991054560159161125111523499925505272055511987612110650859763056982482868776819479952545589538812573719355720177286858419205145676960989276802243625043811697477989056069538528540926701692972091565701978047935679521768399448086964933459141061067621095915835554229937220332486969960578541181335836658409102733474562802246402638920275944969677231347066708598214046835836721450677699390307935607812142812543346649904996511205367441011451526629168677911821825949623765581183198350504999030248678275601102189472785283177869722738982473453792041184922896388797021224994021746870490065732622306644674625493991493061851800294552435135433310708561599245043131932586043085068817955685738296870097398246262469359282752135206543697159955967805558032937982019061343749557427958101806665087559063422870197917105531225250506761086036302138553341798026358802258805571605555793797688230365299821997978566456851688593968885092790065827964672001657903155677787376899441213334413915054384522491127081130561697046201376977340112786293222480381625144860940892614103327861176799648443915512990406025288027943311943467891975662990591877675139918284361842237879172710135531362172523170725337571630566960543640120811791426371622913619758300156190605267276066700519768638807171371787209529608825216619748779244978372446384721056901665843109629727812336625575732332742029578094845683756162845829488465861123043572712806372696108545733475262329052616506881896507084056630628813380273191998781215133252234518765939020649208398)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1763032157536780691038927045723,93912676359645319413880921666798239699882836149431,2476113429001218337484919358712,3675253993133491487,85080896392779479539679114294409544995,273244834624853291473388839,91354914548272297362610000452194932496421737809195,2386975699329657326732950684999,25232585351094491475978067152717131,86969785433220002427147821953558288531361381991756,3723874771756449871246980302159,3801471333081695569,1125503515420822102858031511846707343954196577222673755,287758438723048069842290013,229719520333741153487635823,113277127121055538793767369857340445254305074103722,170823485809402533063148568920203380146,276871759909884333155501492,4125660111468643780,1399401283333237463602421093801300796032460,287758586297000650121364941,2297889961289993362286306641359,287758586026685715627328979,257528946796050264481154517,28337171594062887568859,1399385995750427480447027415750322085840353,1034925688100989859871671546902147335595589767977312454888129969622670673781695015185602725375]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 396839986987280465423053271700080889649955150163472081494195240864565919506822695322400905453226078431062024540005857450590344742944120841266864086443515746249033634665733721785773422924333574911959473658922628241737561044459827930998520241049893018249584839726073678151739428282968375089822135120067031109649670799753322706133353709438043865695629864371323198587687493284987487326889228525212074658642050271993642019786935100093112008094683740272890233383380057584402440387734643887330579883979005757985380607069764617923068326413186509340868040912290988536152851357496053514117180960940998185628679675965674530083291067667584360001933688800336904934911611221057217516909297813833563605243336293437598465583697756839479601409905149516740436304371707481079992516787666442094006692625176502075959825552690209510249415659795499946178714404183772482019247718031514250569826248767711193869141171549966582509440561964788919415558931948498314338334361027682406025310456737685565883212861796741345803816483470897254821548922713212487521986964447708137430281691091035032349971824852420779250358944019280957614281389637341217768868863835659674359460217612910400613465590418803499830868876087819458783581171989451116418238549529592869469397805693466625926200128481582876925581443661786068567874349997281934476071752110730641020373796173140259645618629956531911140267669700694178159794582582805545708840799719317833125970184968001079619472903652562879339671277551853311146781368766492496782881468830307406624685962924131449503950274012685857959280479930579603080083066044712499501873400195021035378446123090869365843127408021071367429399681042561079428903874685607643075583986411581832926188916063513966426167597561993992703112235085758319421086578565412798504441695381265411224146274522756897356035349079349222555281638652816366903969203593357174452463769527345058655569339680890413437032353174707765430890663954506046613276950017693501576495768000943066456099478912175183369343378277096998477875495369086230531505149006535842868188585401666881890531708665472076234932064308760788084096949888445326939832375689075868378791636745252234664514264418901690689028411492268679859870929711232157181335866558628056976718323633420027157736709302159389939875801089695942922581597837877538744529425572633483972625376929388620433537001663980780675789845912132969591416361688512656629223092969125147337060503953707041654270565910793132923568961345498086239615253231445621493087431111461562377502998640464921317508980289116602447325501119343607515384326835723371398670275773886254712996356702833048349449047462114704406687300968807839897845536320624500812162850073474762097749705985726095215019997750598376652739859384313421892648638046962369950541725278726053947215403808067072443728585933016239451878043504550032459402682433522936511606280183018084410973714657055759705031602347964)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [139584156473190530322943382098342048556203567433355,170825351860442143288118847820215010964,3783299521305122776637540648599,139582015476439524382179868482713238517459620775578,1399385995750476998048599011111906389706633,170823485809355381856446040252581005200,1911606726310358863199840782225,3116853824735823762,3832778430461115785481084749716,1399385995750476998048599443457470617274358,11463938861897524970852246993286805460411664383]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 29022869318504717602781296792347206739157743825546281884619943336971589777597138782412309970886766543523932697452308408619611069911003155108353492222165872108935712698112268225543437127094863223374227862661924774875295841144096637080224093038363538884601546008805105422101737106385173905435056822181462655265863500355710392790076399371501014782310993319289545520086072924287768907079495095073892944726616757894234946361321918531953440110547088554178073655292459691364819103469595841021243621311924209028102752773449244718207282682285245256050213526602149893261681414993209926417096030726540272170909822582393022281993585553042239708821369484280393885926467471700545235188185393748562448324260563355244734955156313189928391937751963856161029066060410118569252955441337759474363020198682122173321030973741202874042392329100825362398374206063739277362546452587123917003110907266911969340376982698788673966520929800740020221105136134831796025421983700147451253921614595537549158240190543705316923326304786075835372303605148452388581397668132836182513980522853183649309767110468939974171591649497052566501453078194476403922136799666992475300046371366439076383334995930255464102186132220796553189374795834534258300581448955152524668228009224342236116719315822262249134495980737901647625597257876923287339860186203535814911871672074438696874425916117014951794695480259784918760705967856124574200670340964649952542935343181988951950865277906008624527803180767448070905798587566535590415823829035118879292495510639147310076261471842761737467129696346973343091970472028705459370305061521345226239182108271368431108464213972627829066743274942366379056952751249533858655386382247731365641159234733635211967882672033324764788012549023908381022901193749318436335972857747056476884900734496523471557732453377419071587866283361715603153748640848106268433481667888399093711126908070287742045308149009455912943313450221421717430118740356577545676882115365962225784338002582472462206174537140999837671712568370196239322302047365423148361116457989161507452240950301511439529248067915186022180213841449498500974566043129376320293706005357191809213191701178186779495021730525772646158538802657583965684954212198466911364252775530153892311057664478458456030881264998204754823888265186410034534237355446253955284888862745070509633635459326566195689647408675831518714702444902943784555528968866393639533392050245813834762640498724610157719554385350715869087816303901738715734545985919661585075490860326282171258220973712613423238689267744418741242172650490509804743639962335419814100723327588189706764128831111994393572987568736893354063711615368762516314816503282442205130912532444499561455522652265500090358205660183512098690473119996380005319274271564509144279453669194965784078007189201948440690205147133)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [20852476295087326886773198273038361,255111390304719586532739099,255111390304719590827706397,255110504752891269138303007,538783247910945,538792912635939,538787543926821,3909388385120831528,14929616471421500385881686692743213,3981454775251781679,3909460952888264753,538793985329203,538792911587381,3332927624226424888,538787542878266,3404862071351429181,3404848875600496704,3332927621542070339,3332804476239759428,3333035373681592390,227305210901750399536613447,3333000189309503561,2756530648966121547,295005647095979992025811020,295005056800169633320159309,295012141034544444907210830,310712679785004512639502419,37928667783088624912469,3405128181887944790,2972595670350186583,3405110589701638232,2972696825419941977,4269801718156773466,3044796200899725404,2972696838305106014,2684330109825861729,2792559461285120098,3441027209422129252,4629977526081439847,4629977527157016682,4305718348078336109,4305718350764525680,4017487970315487347,4629977519638988918,4629977526082488441,4629977527156230268,302266581504034150681626750,393664356239487,3441027207812302978,3441027207811516549,3441027209423046790,551988661930120,3440890868369672331,3440877673156921486,3441027207812040849,4233759698275747986,3080783218087512212,302259497161586142177216661,229723652836803212342020246,228505427822304283287537819,228505427822291087000520864,285334240503047353600985249,2337477442784965238618590202022,39192742055,499217473882281,2972696838304843947,3080783218087446701,3080783214866221232,3044796226132658354,3008725622975842484,367281180330165,3008725635861006520,3008725635860744378,22433961288886496774332,268414002115584923433715901,4629964325499455680,4629973128035977411,4629964329795471558,2900529283440003273,3441027206738299083,3441027204590291150,3440890865148446929,3080589700819732691,3188689286016157910,3188794839132424409,3729294964137347291,3188794843964328158,4305718350762690783,287752387290181791840159968,287752387182086604690245857,287750321146750349220464866,287752387290181798282610915,229721881805248148834568420,287752387290172995747137765,4305861304722606310,4630226046044096743,4630226047117838568,4305958048055642345,4305687561752758508,4305958044297545966,4305896475404486896,288968249842247635700238578,24795432666130881693941,30845982844473566054647,223676071791196132978903290,281709233787411594732620029,280504145665352772070099198,2900458905568954625,3333052994590624002,2900529283439937797,2900529274313132296,2900659048629029129,2900645852342012170,4630107283754338571,3188794843964262669,3188920188289829135,3188867411731695889,3188920201175386387,4630221632965200148,4630212836872177941,3188920183457990935,3405097392878209304,2792359320372529435,4017551756753848604,32173914217384145504542,230923574609438721526712611,230923574609438719379228968,4197796888599218474,3621327334833539371,4197796886451734829,3909588523349068078,3981615318176516399,3693384928871467313,269622632606972250365348148,228505427822304281140054329,3711282790689392954,285334240503034159461452091,285334240394947768404560188,285334240503047360043436349,287759176700890805498825022,34831632582670418069823,3675247370293922113,3675253993134016834,3675377153470548291,268405146561409287078234436,255111390196606807196780870,227304030166014491901708615,285332469507516692287605064,228505427822304283288062285,3404862069740030288,3404862071350643027,3404862067592546646,3404994014356588889,3404994012745976156,3404994008987879775,3404994014357375328,3404848875601021283,3404835679313480038,3404862069740554600,3404994012746762603,3404994011135363436,3404862071351167343,3404848873453013362,3404994012746500469,3332927624226490743,223676071791196135663323514,223676071791196135663257981,27303361114261061028225,4630116081994844546,4630177654647835011,538793987557765,538792913160583,538793986902409,538793986378123,4630239227298990476,4630239228372863373,538793986378126,310712384565024142766688659,310712679784986916157442456,230923574609429923286206877,4629964329794423199,4269685155697150369,4197618765568035236,4629973125887445415,4629977527156754858,4629946733313411501,4629977523935005104,4629977523933956531,4629977526083013046,4197618762883680697,170825027341888484861374078853793335741,265991427100947728428845502,295010370147080373776566719,3440890867295930817,230923574609438721527237062,3440890867296455113,3441027209422916042,3440868874915891661,3440890868370459087,3440877673156397522,4630120480041355731,3441027206737775061,551988664093143,551988125059545,552017921395162,552017923623387,3332804477581904348,2900654627765504478,2756530648965335520,3981454775249947106,265991427100947726281361891,3981393199377566181,3981454772028721640,4269828108046453225,3333000207026309611,3333035391398398445,3008628865952598512,3333000191993924082,3333035376366012915,499217473948148,499205662722550,4197601170697636345,4630221644776753658,4017666099252251132,4017551754606365181,4630212839019923966,310731423748865750736882175]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 50813240484671735936448106064356312780894196979253920155915007873032685751845289830293587212321361108537740882815659318199052064013260203078047551247892699305566689259032720318417623211804283960847538518413541748702445194208088718872869726618750983193044008627958785802830025480929391618413583717959134008205037920734229979418015055663170670250914603969887852235764909129185018687169172292386630965535409904798479026089294713780022960958258541885116210789575151896731008494231631935050546109003454003292525869489652668949961588858841065267209321900580288988680997649541383492183486421678374624673985087820669178883267480136045244396840596023935556175065882719946405528548568383977566643205919789692344323780402622222782490934874570617640720574699190347446101678992467040000976503560599611355771420130710082863727956975467256556705920732378248879182990944153448910848071871666206122024934186231305755991128733765195867620069779001170817453890898936139463930137105539169849928821443744214317202870143442471522239560465552675677471949684048834376610411425766850959816930055764193565639566128249118919316862372332437712254289833724938520370128785720986291497206856539918056505173221207196699071571444366819436732347243895548359788691774264789767903241590186492244628262663340983667987522941948986193922065132488441137308801994310256194469686366991638034194005146947528965063682560756437518730471053815174839165888549336306952083917908336071672682388728729901017173223243690450568099923100362259862728196856249137434690063098239243719407305965921450099099086316530458493768826103745842606559266595106104078175042927815206060093435631262311636824972015899485514420524061575155200562626092212055892432127864539982442754607976215398090426730874103169159688880300566749655002285653428499640863965703974480056050896231612051974381330530835219684635089237175265768873326776788903713733286954852682600572719587757869608491728306076143262969390958166090129351085579878929122906817870106928055063495699005612700760961021421702219682278848559669307274429332204621263987901706179468801906223958718935326149900632995263724903510240430283691794385436610034593178088875983560655309347417287462629417445935075504181270712178486739472964891015130806166637762354566446611307835552774191101130819270364857998285084918533215452284545643916700756508153007589030618394517818488468543363739016655769586741542251484679403563773149488785308160641083604898024113345354920742017308492855247199153600119819743700902782068186346199544354215850241220215042334756438442682361100183037412366073713884709426365431344855919162428826157442806846657872323984815500679715986026066134378190746479852958136511526780383773873727110181539603909702753097636435864221350133406266465790711748413909945923147027437700799717011719991295502452952401431220244699947567194859914268167090557038202995180995726223326623590567104041580347218796234262485839524536350107067438889030820269907350347131502578598349368365599449027031960614186268837366914323986495433411917135199983462297406618691288233798442351638427175370015218441472980377553769851340950942878606953602262612047052244493405952199197532798726796074531242418996469785184436925596644080449796158718274617421697345207921322516483851593021931138233947459300750160839352261366441239191897351354363706637053300916393395914261652479419880223087507534243274221987133608327065925792025671602068744258327961980469873052405677213507426118276405648805403778216865263518504599063250105346434162559467611522311587664202833331841387848845613516761228835628524283046646729540838068325133898859459262236699936847418197635941631196535104385894033995066367794627580)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [310712679712929322119514627,310712679785004508343486984,4629977527155182091,4629973121592478221,4629973128034929168,4630221636186819089,4629973125888494100,4629973128036502039,2756535038958848537,4197726519855041055,4197726517707622945,3044800624179497507,4630221647997585956,281709233787411594732554791,229723652944902799149255208,4269658764196858411,3404994014357113390,3404994011135887921,516831403199026,4269929247280351800,2612397857966017082,2612402256549464636,4269863279802075710,4269863273359624768,4269775323435256385,4269788517574789698,4269863279804303940,499223112534597,3333031001673386566,2089865254935324938251895032392,1881845372476847677899919510089,2089795128825477468600090970701,2089872509375686286570629319249,249912956384733584135972857961570585171,229717453757770602529049175,4629973121592478298,269609054272026561259457116,166170619688904249106811667102612245086,3008725635861006944,25476598186909184488190675033967201,15254065700441416714435151160560226,155538499821398044755369279889471949414,27303793582970590906985,27156237644796067334762,2357292942646758850787544353387,273242325795557675288382062,255110504176184198312184435,229717453757770608435219063,30993413601521029469472809687665273,2089795128677705346631693978240,139582818314155704872877783470870948928715583343234,3008767404686166660,20284499476161637090688082078550663,17120235596805622510076317786655369,2476107380977180507113488534156,2089872509376262899080233699982,227305210901609636278192785,2416686261895964007394438433427,4629977526083013270,4629946733313411737,287758586026685711063927450,176512763069633664702696095,8430378667747825216819646632867127416550312608,18376625373795758843743072913312354685219162803,1227287606038484895665277240213455743425727295466195637,253902912824026248214366981158599379644,3763566225299019015635474991805,29517817290953390508735,93911204472335966463151448078963288647979146922704,34387469458657462340306,237950715709142713034498805983782062804,4629977523933956823,4629977526083013338,2476107378171798227236154657502,273242325795597270055209695,91352238420720894773425918459903576767573617691365,287757700583047144188103398,113276769737390194680819037449463203127264531696360,227305210649509225100364522,227305210325113699602156269,139582818183462019182924580260398727068437694073583,139581792447172245314398615415157402949422311951092,1862084285049006488624959998712,138854119316512963189628487918618277372429855247098,24989562852800868305889691612629758,2416732204175910064960669371136,14442521696851731928376219943717633,285330698169505725337717508,25962752079892577376419072032885509,25237776137969133472519,4089589551531870985,2416744297419719925040632449802,2052664329748755115206653801986368585321235,138854119316512963189628487918618331384838252579606,1446060260668045837043655658266,115168234267,170825027510256802277626386517030751005,25475320552990240451914939197475615,206049730578229280672846980363557882657,3723878398533872699535383087911,27747218057275863911210,343358694969481071651867438,1682526846191966203091601276654672510896960,422938465467398003371904258689207159954520252527514660614911478615,170823485809392861655907098141006449497,241809959085463946694445914,343791780193991348170995286837226568029282569042017683727788579203243354508131,34830839625847099542375,2337458097315412057202722491240,1709659701864208183670405047196437051001710,374782205260624452956703599,208709727993247201168622592194142784371,4629964329794423670,2476109802223597300208262073207,34536232504485276044153,37044989691937402342266,302259497341677324943641467,3109852876785516261938761747324,3050406367014830200567182576509,4278475537019274897607071058814,4159633293247806316026236193664,208698693768209177803554084115024890755,3119763660248158960297195817860,3765457927076236165,20851515529091283472970354087349131,20851515529091283509078316748524429,1399321520647090216189631002949213993585551,295005647204066382545832848,84415876716961412427884176111985216401,1742416539929672221661239593783817736833942,6302274249010186135684194542459603511943302780832573279132,295005647204026774894037917,11463786354910211758941030053693001370753289123,170825594318306785201345882304266881974,18778523406624804517959340297076498156054203321,11463612130338348218634649924339829150997040077,51629015384393821453681458488948285777788758519381047519497201,139584870097036881923620635861758836663374252559352,33914734211951023788997123025652729,696965418741909699177306970215297899219964,7847317132555608342754781127698286363026113341847342337023]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 4916108750723633324078403297078219710757897521713043697412812025359079313006682748382751699927757632252653139924185084211548290762450047356307903886218239378359703106093210241669218947004107168641778448478448971217681059987716214673572751814937362089158333047060629099538881441636438255215836171701941083401117537204022451592579552023933682675456802131518932267343481898366878974920512664731458657670281679591464264482207195972496570155996042956256261048803377702141035576593141901245080792327414090387543702959331717581333737596791867708056255110863512329525700467770745395247256685419083092943355659860581239137803320286574963002897408908951137968292483876362262778029124224526296535981024758973259992476585030600639847711686193888470706750871931314557623988224252891664461857031340267702153642328894353557541843838504117481511743378338828807340659524418391010045406478832064938650840815672608250848832352144925955298003743641113571221428087172116445389124368255154386341304843731470464966886062433053722896300547491048964786239838690690294302858538867427561332773812548963111621516226622831130948817411549730749194902274894030392442390096990217487550463611816498797268077401681775713914989685670732229824474079595887259181686925274444660547972144455722913686750063809274016800674299609724416155907200390713354979983997403628246767750453006090736420493817562800378277030654902443311803877243912087149564322109871739311943198013434414347500396717830459813288247940213541672096084019627101634989198078347235976867834359221292506705165462940603382457985628717014464990188636843696688068812931627542208322800648943695487103059811876156126335633641648477768080302285837192613425883952029285222023679197088156917461090321950584458786205747495308749951595479572991195691671733987572199031942921271050441988069077440201410625268579870231682582512807402823825208848240753046501333550315672015278213331315050051373482089101429983034247068557594145608218031953936741145456598395319235983398702698436707944038052488345703167227858960286851694586037392613659411821418770415415571544459519767345583600762332771632365155219220482295340308896872030492941081562130456087100370476459655617789760834802464228528950846264854300825683129057646116466297029120371641540947847101145314613478237677355503474336920949505303043778647526089790755241641680197957649355874542786398722109347397548548623242246189020948136561658907279071052576566568865310310551110426204568285533667986972555587233200195106195427438284098571600871405515838673620803726356081832811227865040883825445943073207137547376286355932657843572809176262806388400057286702787584438960539901756416987573684950999571922796655095073865006256017174098755215593486132070043352268500521641697939275383546905641222335447480737186266160079893627827155334950267135528275489323075772857635595208496172245133880847392795628608432380270281231202213145769040153853300275447582106990980577082081284532275033077705468243735143544045356782495089782437012421299221452583746987946429378181581079064325944210831346541779372549866702059132459704434807747513060283049049080977476565124583463355391675448417154309306990163901462763641526860432217005072006835546460144539351663487143878480101820021907194062047929742282780428073578662084952623493049614372234877873335851430508496996)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3138931043004267146539885868558419523968323892216165485577,125622431453288615953561247110061870099,1747775317402302949560148850773945526766622,51629015384393093602291815011587636154634124156919766984838179,25962752021863400093087530717989924,769320587037142106379099894418441099187043372522458160,212691976354326668738158339175711460403,30507051718885703715301507660008502,1023740614792595941764167024464806299305853144820894780,2416686261010267953937804839997,2476109796023329343710872620096,28382919959420309042156663951885651318105056007164777697883323116974689391,658857118745262441616988129095823808547956,295012731618442220702157941,528258591130755015264578592006821061079452710592739825267565317273,285341175325743610146016412,170816102130816120203979388448480709790,422938465467398003371904253242696177402480345102831470265771183343,6302274249008268168149951893578871599200164169261631098119,93912096540270156238673482060077931250420510838025,1328619228268290530752143922775737203051787,253892933046530587659297551529978940684,131787672507960654454934797,170815939861629723242915367584627870994,3060342537476944929570284129555,1399398623984750540523172690150562444234005,25962752021863695313032711385402646,2079976642804085862032862948498895151287577,222463898407750463298358555,1676988607523698393455331857067281700605225,139581613736316991288566940601683959505286310284588,19797969284453195590540939729456429,422938465467398003371904253242697718954741905458331085443306278286,51628230647889617946478256071043046093132900332446134821604777,238183181626622272690867644,6302274249010230944078898601252751451911323237894109154768,14006065903569206590508691727107916129110773205,422938465467398003371859651750969888160412357793382364277549977072,2476107382894056614918649957874,14442521701690533917550152856260086,1742342762664134752643244737052279842033146,769320587037349014676539846262183956532454128094170623]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 94550427507547742719065996622051786979173809323839803957369069252232129513316046993968660468561164170151214318271141274927959714071039789168956033553061560450532180148270501655976334731670859974834886752400102304065849884605549274682706352680806794673178127244776701128058380021229359328718496032133248296517769862551864195353628679632798302640193590860429031394639176855008111337894412709049310816697641656683072174827744390043738932218200862185877745270784301120502845372952890714317780055093673541205017630615173441341142957042354749507412930198443441026096068809398968239720388177165677901685017902266168487988774008159713016736285890845810964179871834092926031689931121768921215392359720912433299661558134480544777124826642589784358555151926930568754759388793643742066543093208237802143058459563323979640784911638889729241465895436360788526509471714717639935010908491403952446026188999596510943044308647968054565757731379651426608838145327809423456111955168126349926594922922207198488222145204626822091620093719733413789493803652450636409537621000677972510498602578332231012415592132106363057961669541621505325219748436273361202173164650491603319623359632735419755363648306801973399852686969595632762187961875761857776149995474391743582667625601826059243311462892646682925263260459826253286013009773237639428473170976149525116513839077192267618794267344559273823400614309750145188504815215088424549564033116016191842112515965131613876902830926396829326821032061322508991021206463309136543874692710603296803759615195486463310669773374705387525358966714295123500372524689025973672504576154187833309518025294056034049981024442127617541759327676481749725571023905421311759212018532850154112918156655188047174215970946736620482230542578444337961048661007955072972353550290175134467022383366200060798631675507160499552215266072970348220975089499514537801053527396086216439225217727464482020819883895889743746007353843794636477696849586460283049188257776944165022633654675610942294857985175953876217898986222579030932969770126047989446904115147330198010088179085027825061640877667414669864029409617849365806411062391941245369445391237446957992604167373893961588645326102292869169175453681947800970126922947047995851264934153822728192984812865510961535213725611705591634309881085954119000201798601017178281072879470132524583797291313859750274333596445110370492363478730136644196210131965845921579883692875086418799469734161854930855130043456219342941460820995764146631514731139629892056638144107291742469884403466909046605670390350800788502573309566226219484272301835930819548183713654271676157768320363736451883008644285232764110619464455470438608020952592209764110190926987090018157521253108369299438174597632658513791246470703477391140962696359331692731530736838159402300141390154538198369429538299305424324931573529121871526429042536708650804430572845311611573579189099061219719664315604422944380013691611816500900181866713820)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [287758586026641718786084355,696982703330798934585419080196375429762669,696982703006072368314323423970137694260846,696982701302250926404440259915578124193412,5709682303023148663088691133232748903168724676,2416686261895387491684002188997,19797721645673997000513346973880007,2545351016734757800170650488520,1399321520647090196846817889115147198811850,170823485809401324137310939892518670234,295005646555508441437851548,1328619227699976994541074915127802147262368,84415876716961412427884176114132701090,51628230647875732833478961393840504255910490640616289129680842,85080896363007256885965077529060888524,287758586026696706180206541,51628230647875732833478961393840504255911228564435627179724785,1904774467147025134817391673184808034923072894835206336733611522555493173628456959]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 5320927710236489655727714275095836509658630344839494184179352781029376603578602531137778132701706716719383566088315814354160232382288734031110547938198526522306978266290900446927768440309135712586506982694255152582437834269939349487232043372524334938540229395583731123039300620721159647909230009806528383058886812568153565673492571993157678609280934070388950841513328549521027272449272684708675502020196408959688054576004288754884727894959536048941152212877399708970605274360107197888094452256001150741679232449456096927107047986930008457548472036642396168271630523865857974129851860782124699757252755884884343714388760709376302930492174812472845102832393539137975670388248838121050933072464883455912301763244711164325452335417885993578548433436524671085805605124750011596188043080025504553696779638957770285762019139088304487119554284822059151802373326628248237524029656532677285827844919341466366424670805886761332607061250805122169932202910785298184136002833844382531273226933441299454375595904670196955238275849604445791580507873829047166381485916529566451440218166904102341054729421229586790094915269619384985251357179498264976472773593941086399864455673293455921857837206050325667625825301125320187964357730871945557475736733045359516645308289112224532181786373122197859774166339645415506507725995305154762500782453609290579314430298889327306047473870640847935178486390226585941376349432806388997655083424519868589839713725217178790690612927167518681054820687306593073156410929333347929636494860568814512023870399635124801611483329795550806827437804187519731000276801815750724345802906545257528575221580073401137404279163534937021638365151001416599114447828156560146395049526660337560677724343613172519880556786329741128479527117387538313079630319015573036235535380096507282960230116910016142204377854436231974229390943047708203786718849416593322526298660327812265225429019819615345922943669555525571057060489592828291967554723469953354675014223736237342009799277418527509173637637246169955416192404985314404410758242245386470587330147489654537773345525254689366292100759409106763331947178727761347122770895727465596619561897549034036015178331620304532847752632249156780765138980896138902712457025108177520138352735563105141624158609369305010601602836401265318576784607406061813424279115963960638167521817944216115021999545502498030502118050735524867818593524086360055476964418599238165846235496138812014999857808773842811230379019558243989104142867763833528156038621905558595927678996249641816808233519536216153285305058957202254016113914537304120076963474891081759523944753662184490001663879122835023851886001718077010168965345117784634533034316610883454094838481037057616253031511261980420335443105228884654332058262400117342945492777511928689428449965694729446524250445109754236508871127882444215157369287240669536484979356517287656973230811559548311463263274060)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1399321520647090207731430450765438322233455,229718043531108428878303418,2297889961289020529775912374460,166168510199423331008508871530253340872,17119799765744449509766695501648180,20852476295087326868758799763034422,137392617777190029545175465695944806254165578502458,25962752060549764298607204380889474,25962752060549764298613802255962540,170816102120906552456278772357583884720,156864157707006070136572188632978706870,1285041814003238052812431192205003391422904,11463770077185960238768784524311882317685477822,93911204472307386519749273056836587549630696116716,6302370039117169284211704790860677084929096754335882826239]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1468430597628966841736086434407079129580828521785887291282144177952986386637549579515783139948361764207416538652527098544149624592663051746566474048253497941020300686955460963438113753248512539028644527138091548599200077521456728404162657822084103911876998278874125145909752992082635520000529296821311870416102509703204961332321629345316895645185372836568720329653529689953709607231772500177968607759734634684158446148640762165535609047609642437570609397987527350006134363345248645452939261530648383435737536425367004202030251051180626957336558833233122735242753083291187607278672623143633015470653779084861780183320205966042753028619562011203227960415951254246848428585036904230786024132704507295763186735577485695156981187394383078661393579694380568260590782278020511296150152932455161907283428734219428411752308562744701272598050574991279906679386820054095618032797778036578367266421175778179815898945761616557627485999295155777850840234076929349957693999576078051995003295098527680323821475791310909488389199933779793678135643848394507283635491281995467567784490124042265039522120697003114892574284144248050591318444841981035788286363863648442554750836838961921615723797730362193123825955518320646403791006206203893843634365407901642693902821290741967535100833934379539147576595200454718857541752294268296883280426443924298370958985969039145265400835968599271101760655916620513728417997551623136229737551601160208019665629785995153643594533828873470294505218741422586701180547188730947743503065614398947214458394207196433925500039213473283179689610124909226300498175324178569109430953649370178523407383482936200338810147408017932982421166208347008167912196678031297753454281536880452696495576556459326595312868846056369481114089249188788049773242136777716718783532819478094035464933775654152989116494582165799238961604175826547867283906461090168586542054949035672728654852076386309562750839499384039310227012903730642313318999590623551339443677755691993126861233048377826660383191089912858903468321678217243273058876350081589292557546939295910622194504885833806209734875697718188635732519523353400091707076958347455342004620924926591926448597930539320947906442900794576000861479227404262835510161486654286738778171341996508695607308946168437365534967652338238937409020580950331057948442582861571157470604781505382747039487269493157277405267890993864569960416901949634734145513755124661628889034884589954096633565152410705563212787707558604886951558905559916238057704048641495134022545828419547810384904728361593785498671708800426830661926909687474225574632804787794675948522799656583807265288962145309809706685998670772641147917633907579007408051922539724524650732942673104541975323848159406508804102799172692885659477342976749912547884943918274480646005344718552603201138434437211634227010587509005648279138857480437701)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [10884048713321132592530930047786831969659539977,2337458098200531381621383123467,2416686258943908358509164384869,1862038340113431802014010856041,2476109802223597300208262075005,2476107378171798227235617329791,30507289394910323049121126201184897,1399385995750239290591318503836137028211384,2089819308227439487353672815290,139949308749822101061003533833106374730795984704207,1020149643147435606572920230611,287758586026641718785823444,2416744297418278671991918973654,200703233690689545283457770,11463770077187583049459256484352102305099109099,42297366325041683813846799353698611090871283556933364771195707757094130422,21547634661102282232629,31073919300012798323253779356963639,89159985752363748500207219077689221374590731047739,2416686256287108771563045278536,11463770077185960268524077641470621793826657097,2337458098200963931694236062584,1709659700647402259153704159668426920416126,9168609880249935374090765647467394,3387146614605051960187308069764,128623027997691909832500075753693634272617598833552,75109252228188723651690083224048456599,422938465467511750217549890070199379406388068459225457765782443007]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2166830009478554634068924875287693978176737183980777540188206069101730896069042496351039419775024336437402657225878025490652227532200446620137777162839740512559103197017474827890553373025356246126628514047108604567687181243452893825582402349271639775954680808661363163775828905205404632771502934964774155663653397517364097145732262172214326401493791904897405471254443263706442112377097570803730846123492118660270531342706385119580298299833892817130213937896099163849554735136464225668984565264755538648857287708564871116267851812673603647660859353863786019345212985674644162398968694218959007268679672251521480219589977185062845354262018606559679141068965531852394413032245273269670383137903350078049578631713975161041589160591210513230161768031035854105264822031548580547965093885772310542317361971278988795771910180581157940595622957927886062020169417427363598978665351176620574463096249287365113514784720734712105011831335576181303274121199990777157670150812482793420685398488013597871757580059671594958418208634384810949303939902028745364412457467263084777331962379783939694672206085738717148115052258786522603297830524011036575668079979287876826874141335169967752246938735732169687685138450434651797872404156650297779643485654895794755416144188679302539110795812009443593296702050820045803610614946972499017464471973785580779714806364333795525216966201045991143651964321050746701567418326809794797406026858842173339455110209367680598507330841027243647729065556031896720989487413925706114815179216434561220123989526178717852251395268459153039178910077044144477335531953441368418808000440402167316078753240274807333434688177953324355370292967464242514126163999804681450594775901146138783392499050201385442393130888412725449640641994757853481001262866538451949888892517048870826273979709335973337981277070212388274592294551686330586330725718276427230842057860402452278324220825637698678333118542694121448229839818716733344504022834765693592005177941818087815121826461723085835566547565737939094126157279170215830969797540130790032776675302456672171506460858407579355647379261780016350630205974846843422014265397943044890596306204604585527718012866307957658571426991649709978227581775421240448096162252291061685555639121932493173072281723044895065138875968519427833247539520743597335218341260158244638841460955183733522938921393900003613660798794987748161007905221167077289057477311867367035397285545540592457966915885443725177153814404003522515511756882283153364660461190469956446001191576358965539874509959800737819037800816804021220743905257584462286732303273802048757872791047678165330926857032801187292669442880637286393065369226224690958877014469443871726644076631678383819126570295363803933021143420219045831838150534856254460443419759955715046416021315737771596793683136869947201628054828315893893170986176374418126325325775019686898515674360230805932941878102086112923437573988)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1119215073272697189220064154650,2416686261895964007394438435901,2476107378171690132048467416127,2476107378171690132049004745792,170823485809355382152260506771067131184,10884048713318455284752687084135457779613062454,769287333860606240786041658308063585661582870458586496,85080896363007256885965077524765398472,93911204472307386519749269427697765313718399194623]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 32127912009620436713594463044815715011865697327546638900927113846966830945139470025647290716486175200559867591561893933241186325597984898936418732470379364879228349717043261186546565725864892439425423888182053444355675028890139030149203099203647864398202991979417411604790910681112555736569541130089138186557676077923068719119141447431077629328420228932959259309849677524424113295163298950767127267414020748181627324862891900663637238914664138925303242167421521457882641300695473321744351025853443331122350998610156622335214969567095965243632378119769015241400008889387534694692253484478038428960942063976115819614838318917988779412648368526228262143406865972120729530554340965110405782002707606859584708959678812052077816159531248202140080326015364758871332902961735789912089284239674254208048679330879874149733727113136741673471260828839594320334174333018704507077184571153904388057012917474672832974413126816646497071051798864492459843805564711948445169944316312811264054926822191627279173798880611189933205048934015348995300140159038979122379581465490449014841601495953302610400928858830578502538744443202564087554003366061443640420404432308088581389499108124793585755468312255251255175904873396336196509786135502388516549843525644238261110148663808435685611892448648162063594802224462084644043236313222529580861536510046589503749538806680870612823037340668841922679181998645309325773441296132025935663026657862145927160984995532656174105720886515357406071818898927558119275029555400516707891366635620754663581110944985266517683155185413139689521435725487532322144583528759196205546969616441031037409186636704934994676560624847776726664488887771081593244210272262909557179457336442666194168558417201798098123961422337386353056486691521566482609887003301007018402483817945830559331744498874228903649590472000124455984441256303270261373009443730533876635418241321486007625643379278308010380499602682958934889927594119387151223869149194106698908662729021762950555706727293119991387389541592730439630821206248451730442411324956565210402879493398459743477051070537334399156273885374258034944763920620432906624290681729317255318022688277115535378459345078777454152385230406694863326350809975195031724194009402450430606098727618876594262676023450723389729984102016666517009995224425124857538370098284577993927010329102826211616903285999019788866186848899093316337671016168321149674157034541454589028138399292789167187494314024403542807683510083556712208447395816411370383094382525408752211240314380874069576582071337503815508188164722365473081633726036466767815179019112465285954945191823626571453798992087767800748603237792772473128595801117814913104088537247728650888418047626248440497042264245186955706840793287129764648453375040791109725974559050468526071348911496931531322658920101896080096)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [281707019889892360548242946,265991427100934502077027843,287752387182086579725751910,30992789678530975490457154725336726,1399385995750239290591318449770950460954364,422943688016167564557358405314004894994238259175611953295155156740,3109852876785516261933929289479,176518223179791887572031240,162184964318824298441115677722242340617,85080896363065286210822361660052199179,28383351330098573221029931555246666100686117482897308085393041200239826731,11463770077185960268524081183803936903634278345,1125520325187536342893569751658162836619103940999010262,93912676359645316087377576154585716169459229153260,170823485809355382152260484780028614637,6302280226914492799886308984576888524208922108077288609782,575674555411192778734428851748148689227218930921974231276935602403377416537847097863691196630951344887807]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1172887594064199636255582384318811741455674276229298034398073818450953205643423317215655432123843933219380096880255098374306402602442076902351329544762368133568077045550179324637377477201127526929219957736002000300648667161986400784229385922113746509447127322307125152690553209006689413731921894986568282302381797196852145066464511752561961659023929370139259528388148283026083342939028704539392565578545004496788182696154026190008723921543772014054412067881517682296808823772288816830799271749675369247875252311780570667939567036338680214941547240959009126297064479741984552728975358746005247362820214419491208156154431193832221493184414708231598068859502335774755671216834987506528330644589720429028681692795381382692058699555389044513199333456081991615040262053241646463485298723270228745223850230427463757244395755832886279926718579973698713382580146947420105698937805015920048463545913902705900182390996159639590299639609274110324308269697819516678771978486346354306026773797679776217847694744153379008446185751059348482497272288328584920219472146659549014168136250090130934358371829913831842748635740604483220226532968528365762224073682470573805590322657195839251045831272970863863725991740654421430079717656300809846280354888582493291723721535185331547147659209964835771345402723379323382361419739394540863289569675823089057032622671812750406316911124522594270502256129175507798778404079825228301439876966004064334613864714852012599924967837984438252696169318500385904497358374315876483697332056320499646950598483373478779568897387381260123810571434405468686110175893179725099488077815331821228322747339356413672885773993967648200374193453316982271953911785898734267675927728807838114909103793842727410457197930039063811792327101173119712258138695054410528833336201107740362258349426515812576684970086114635446848390480768806238526399998816142068233817486396135766386098652580581814675923740729751139607033166649391964521487052714714397888865045557126230410445132675340815422346005054205575494572762694442035466401561599154139707332757411484347454138223019836888599475936623378495107379013701069529751091593492721464794204367033618969700782694154664082969704541579650704186697467228841388417099922920646622456214553591039931975812510917929714540755169277536968970330266490417304082634156284143382086178746766251306223871465446211603382542222116196973781796794476139105638303844839124631067598731625033584878432734443123746742363618084493134106344430531580773351199066059936599448118781570678747394179561092553817305447264611995434678388079345496114137199755206095962346919269825167698077723810077075246845986732261292403533648404950814178513216536146385912607978638264310398693920626442029903579277473185868476091322315042450299700601083863998903762637718625138331370054660840576192)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [85080896363033853696772495933120108650,3169280050826692272139925969007,20852476295087326922883359958521968,20852476295087326868813776151009393,93911427016958736733311063744272820723030397245555,1399321520647060502001910694978728890488950,16414709743147650153678906864301897546713291035,198285382015435887961594146,2476107382895281602813387757961,11463770077189368218443627503065238853723314572,1399385995750239286964098269069293906745847,1328619891827226780374483467097779200743930,51628868243866524350469651926581825795893801622180028633471487]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1234007132458091147120714632628927130050902995022352962779388343851383445863712827352039335723988643756761654957507204339822869273436568229311034091192653465832206646130993550390619027511339661492179840656726904213399207185443927563353447628268625867821933228232038588907334383129040472416318730437294723218160625141432973460892904327575609881175734893331444513893557261877564745978260060935561861249548836260562067686664688321739913698270903294613688035016846689170053942425457813930293608308741117239705318661724492662252188459321680763593477533931835369017312200601740037090799486374377653577206909108732024647911462947297765191451541855010672336107050895041740014482349184719305469422387180860641314666270000988259126894831815569351270811085947392333082452697206970056144539227146231031376882231653824734337422296430386148245566858094054603583758230963073954908504290724381579034603243018411146558059277947111316840051157041629202544751800395497214421504205652499510889689976293550327846341469655632089197413007921265240040093179860246350549603010326304057006297715852038510587692331811276805345483243092952794806759438485380056410222733933049871886023480822200060507980796146196473842867532610730486339810797705354605491789683086887043139185925591513522728710892816952512367097245777395122606296330750817198176734210747945674193997918227628069611897569355320457618253469336866228285113448783943045589835383428602261908843518822224683173059689695843038862696933884315754091847483329112792047325060593767100700300667969743074064280385620259286898686886933956516555168262754344626394828599720259436594837326385373385590724230217737337374390748504224221458737133867564270528180133880863198529542618439692804080218961743322806529591105699553908239738688696288594230644429566390627992439445372506167634042854082049903659703139745034176024811209403652071342429886679329745801196630049410014553697083022072697771436738834577753881551215306806164489793386360381071676496780166330806364715655409163809463244468534892532763289176935422718657196067750805033144520883741740188502597632426536122845841772815020401463757478709877426798729451596825050614278016509803431409434773843035392304529818525919257412794355969751363137842625232191501679249434360773179293345732037208873493111848826737690384478558417439044212628609060550180611850590254559025935206035547654716752236707266207173700879790855456254613759948455188552593958414884472582338267665630059034995302381525137884385752743741712886997509466986673202150842808679505367649400536396423433052047680510672084090435876320994914801920875881387809836520598384983778477724202540787088812015464121036037664062770422999814469681648156804925826061269305773080861008544953364856861623750588694407853691982673676973775443697686164693418150297619647056817025161201874568695803380)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [35274102256442298292768,103893621516,3109849250450833332205639359317,25152396545896978382392518183148375,2545468297740152205659033197401,2545468297740152124294366681946,16994567227276085073140804657152649539180288865,1862175331674421422650582154648183898856295,628634369912067147380249063715758254838917625844572124116992088945,302253001853784446200667017,11463873527683075833731638245661477718794886063,2074532132235850228654883381000079289572277,137392617679182060271414894726194615625565035420601,16771559775290779227985713749868585481400900543,201912159672550315987262400,139582818281463340856204376547609708815893703384004,11463873527683075833731638245661477721210805232,11463873527683075833731638245661477720673934330,11151521518827139077421416630744607834477386751]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1627271064277838673373619032138849375579593669781192051263074888806123085188520388406473392384127875148115012674687646737020130484737791472926690362700778854586326379713853860328305601652342119999006821218575151122509666116053951675721118002550059976340630425916384291064935384974023248593657402637021005173802046725388970446740890278572953474282189418122192210765972863076819443286053354137626278983055656283637187925113698611375554051144719631157868417566410173359581609416305664679488044656571450651306163582295428660091238538097328936868127919597220480794402311198889985050262919851390571748324592138818810600253266081583889208967543960986022571494483746695956680159452752094460843489092390275708156547772277002092775595392439815963741964649955061077861054375018727430764407936912764728499610439190255678822826744192031158425313795889980488870559489462798528996155215534164569942026677225779490417068474083963570747939654278208174181245216645766138829773456713678763747261132985571840490567369887586060139870710509515144015340628615561898122058634916232781634125180614060965695711244266262725175055499903376559712412611555449327307185605428900922024778133075500598389503311399163388336555402102906139357791544170135454194508514229354106957820179165619481660096430416345791912364984126027476810064467717874765164823283229109320474660305510602159106864686283145326696122251205946685604805945002385261938447045826648688425410136098442703914488671607899651977867157949569893944748416578640524938332319830217758332440782376627372825837301521326115337501032289040896721647184627482274327303576672555024926142373843933862646968702045433485721727140344350842591176173865706481530794468720416455155640861466731109439428024098751041283223705050775907564789908776582534625943712848870186934828230885004938273153851112780065432355137509122631741246789431539025288276305268381215019535599422265589753500122659695786305023660406306859197973611080002239261265672938345690623440853083902236043800504039462985190777217095251548583453355744918400363447287712083323184421201670663914495586454568959016310143900967057316942281769041953098517362587791697536598492032088118602827732402182790057771545719619491904545097026345141214851001373212944632851286688735995243432339733832987890759047314454341952124066432479451599501499648168807875619644498952409449077695283724726736695919641469832780298014772506717714744473730572162156507697694210275207225903065761553650520325486062933683251770048533089854577018539587447902284643648558446297749454112435058493843609418726502644683664426254848041690334412367593196564755610206500221670449909838186052529144036877294896135810671386326797751879532224192331436765511002072604972884933359944623216483608691554153817314463904038035158024905065595303864050158356196410826181814992977439474376685332)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [18824314562887478049896836332248081,170823485809355382151774096020271455487,51628451348209455243268995077484129648477618606992393980337424,170823485809355377724375367742445772272,343792001737395872818080517050734057323306506499962367388170919742887500865023]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 17141510859694209522340786092434358694367670850647042542149434603813375232857250240309705924037335175353957280819263504228717647346842389268343061572822762992407017394239237661488674563711056282438883584369692383538736416737392510525661188224220665710839058856765600830502369925797519668689506972175644019161516410348702266919975944313935089102839872117251352163371984787454458407144473240124255818776387189810880488428099799823112874239370487983100271225317026510464485233283395026373346325312601554368376517094568281622919719595123272095282026725335537294604514480499390938802007047033788974110745166155694834393747447548460195418053914421480429440142153679470450619221353361616581687790287243159704748268491114561837875467479727693017930567673444435195994204723370472299334388350139828064770520168399582143987682032021253547558896893739669071307116211333825929243585812498024497103963439413842129212402574367708493738946864215886892183159608119575910532303347290240353261533819719816868457119240313197346596836392911959258429298379200940735258326214925458349229396336417976765242951769843465999721828786490709160737371159560279832660835304545462674518753445644002398729177609537627340507692495452633422818003323305097280174248166773930130337679200697616583105545345408521356455516056880053065671790496648891404235210949311494708305346224096598082516414524523519248972204775287984821258756410677826481692533021096223021983786122894397826552842276338052726116336931941081984273005170414245204957812009444859483633698336512594608225435799552692973442576777452639916540994251885759534945866209531269184835072040002359480611007221968588241059176970543299484274496437991616553327626347046865380102820806923573650273074980114280376278655125022698271768873782786026748952457108724062679890449856355824426817221310058423290053763224464677643778976728833003698144642228639072552201705885201864542936764151708333687147497333864302067566016948034423079664744718038307320698898407846777125202494461691132647049103366366861103606224869527600493491933555200338402537620992736955860177695261039427792816812404493690092644627781069994745301276960556598988620643170430888604204731083077753608457483329647036338957256710898318522694419741343569600024951840312097069773584061243190806870516235674214145457491423989970088718028786325490494843942761988453666249465417300850329081458306401289318020982522185516261665204986814682183914853831828683874887982524258712902638463879380160120395193638077044137461379086815971484934479179475599605067788047846749942714393879943456319710598366736362201807120169056054541446452526442098267266973943879566147069854581333459425199344973105773011056870908998147885400497312926408368859171166972229954328501283781705737886531549807411875710183266737870534448462899882741017341478969201385697102366675836904)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [93911204472307386438500751290847995264011848310351,166170619272886273190736942290231582303,11949611683335238004533802243755411003856857824181645556892767929164092627530264513413545571409515,128617853691185275057089197557736044759996061736628,295012731618481815470366389,170823485809402533062644165761936842729,1399385995750239283333778476910295500382199,769320587037142103056841231073828312386257536647356414,222468620774220138804568063]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 19692536797878034598624822440115348869359912934870685526179641051344548617784617998867914033962782325865607692671317927083351707122008422410124514128188098351826624929949802001413292496703125819335135634417455642531186425256173851382079845829013645075715432517288701335778217407382449482851124589241875178468602811669856975509208799004920947029805611336418665200085979022145448168593444174970407779903096284943518522972137275628152616592735710812303349560581800517847034177187529300995887446013984257877193203812049723910506815170219074857165572656488496356971376999725754934894254056532777242793720003323754365706212885553587607741766049871611323658074173201378519337492578706143025214496942526377749545754522584771083173637243625499616357971604278543496241473834374955724910744124185153968576885366653154454917810096544102623655044245913736384509249223367971397489154297185918108206781019522280821631595217402285340215580565765822506759381846379774695177618700573593028260294846934922956973919945834404562662135105217531355275629423450796603620941457190761985720565608213080469750526597548218464762748250404684245422270166163746232372093650550396364646248260024040418911047069768375909039238901188213694240252857975014414393592722779362443025682313980672067246181530707301230894058304865530524140634170076297475563093231564930944000657794608312587993085769010439064059482198660322600645445802277469780380658855229877700993247558192393544850694834674676989827816106014572465903660283983071848413239707883877597799225186535637754397160897228965404383203752928652157713806650228451941225526367999304250032896335014806420366371574606475154998127135202332953164408668110520990674467110213164410345734017461948636653176904957902246786113829198874510715044009542847950839408782556032845915959904221231239513867256431783560508136616099488217528766295658770791549520507830292156972343236303119569644215320195928119543198187369020982159951707197549144860623607968246624038732242972175327022842898768720558322228568569902502819199312935934843863859990324185926707803343467619182902094349315757692468713998713373783369873204130067697739085187962399887081105989880966979273068245706720101238582259217306273640932255679254225592093214966987279282806230092530114946319155522387032938587885860909577833598777758352368300747542935785044829448981140426525846251566795874073074174316476646862642717931348136075571350044752673495184860393259907751280590249543508468873474050846916134838728923510114705418220876723263852812098858078391705296221957957304569988196948414718070202059641978325037207243108355703235326161159808207016208052258536664760027317000941914349745376828670027299523592561396458275051035086727577868501798850682849644126426688765)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [222463898407737269159354368,3464711909108924416680952147796882931257682529856018112185149533741065,170823485809355377724375367740029853958,222468621639003626236436744,29046718215332344422792315232542986,170823485809355377724375367741103595932,1245246538158007018761111761229188420315318401046176168,1399385995750239272453446100378634807075274,1399385995750239272453446100378633196462587,285340734657628437541970428,5709671415985549592413295249013205993247924735]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 41360381175284961082661802216405354967180162229342355961730071717858219124217320385288840939056558234339907186351257012010900885711331154469246756276408902661030126172506803349347785736298997285309423414568423764660576650914357146873903914941002862129144566672101809339747920854681971266076330668284022479982003836003514514637462719124070007652872367782324933430958939750262131540031114662603969265580074124697167087341530507065490285212190559417036388075050877820653454771577919938895096166555727394551889549879564107678125136379183293603321177929128276278460546086890872804671191297446367979405711948868756332079581365360850898499460244359719308609366485290296471488986402111402697516167554598494717116166617634946049259127891491461031968967544814512737052527150121764488141449488364267777116276890508090548758732541272318214570665971941397588403511447172402182072433235192183902004249557845438590022262011806877141709891510056752151755416394393770147031759761487808576347784655064478432961668594959495407605340858436559048076646103254090806962662032245945076615323596348828725002298031708097525731967576785274361603887687509336524037785048429394253634958722540973085310385855005832907486948067132790007546123648963558409368986300945688586009635178760093906835797102816554432756063543886167408331904700004704627504545234055745989894760175491731721671202477191466526320474218369150510364712749394696772676466765339450096576982098524070655945909613456988942624835472853147234256278200176460539886493329564733826133030283515845209941111473126400967308875872721712060912882465858033919637646257690968279547984092026542504393288328476724384248091490096173591587344655551829660508759896531209617054311925784117554900183359253685472798024099990668167253599586856220578561443394909794575873751138053190396579850623390186282488422051060062982934786765449636359877406399583813923895611367702588979350705139608150365367975748913918747672393369174029409071896180952966962794280043936260906265674807278292894067315351639417812149257225129067336041193593916087853978271532562720664177080127566845267277936018257178310825962727936239947391650489382100777499466782095867549317263912783917472540663567238538646990212575068847899706930421796135161641790984102923342274758151128399048709713601693976062988127717507539152378527036531588980768336023747019428407050825240964381336095767673213171638254070663661217323347198861989343234283634463323567477740633349837693886893546701565921569817730118444780076573580130556724679328075320548506273462421774157519518954403554726594431347715481028742281871851054250808155584784301799954906811754326798281478355312623391991375331842976673524529386547606950779194433604117568796369262959084022160237052)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [20852476295087326382370040006501117,20852476295087326814781575738843902,20852476295087326922881160935269119,2069087614365115213238731859837974590677764,20852476295087326742688797328827141,170823485809355379495515007000134476550,170823485809355380085954963334048146183,20852476295087326850788382525252361,20852476295087326850753198153163530,20852476295087326850744401254015755,170823485809355377724483469532841272077,170823485809355377134151621580216525582,3644806186269638952992829367055,3644806186269638952992830415632,3644806186269638952986386916113,109624086569894904825356674913216829521950501397266,3644806186269638944190293893907,3486349858879638762007859061524,14273876313055349049825088076247215456142779159,14273876313055349049825088076247215453995295513,14273876313055349049825088076247202259855762203,14273876313055349049825088076247215456143303453,20852476295087326742658010196927262,170823485809355379495623093391191368479,170823485809355379495623124178323530528,170823485809355380085954976528187679521,252574171675429103178303880872799658789,2069087614365115213238731859802790218588968,252574171675429103178502074440776049452,252574171675429103178303869876876993327,51628230647875732565837329971175359896201917398734473610584882,17039168717673146319423879193165288414895891252,2069087614365115213237403171794331483693879,769320587037142110369623736088384351943510438589719354,30994067232652108388822782414152507,957903624245652843857241059496896012425010623900345148,9318494874224610867392492231942005937924651218736002818879,9244782423090078735720605297675621146857660022335814427459,2069087614365115213238731805779385899443013,1399385995750239290590875637863179923120966,11463770077189449031098059525977845813908267847,51628230647875732833468070365798731487569551373394962005353292,1399385995750239290589694757990095321621325,939944692126130708798354180268851106300611888122094414,116931594756549419416424616678369966106790875095888,3783455472735853028625296089937,2069087614365115213238731859791794296775507,138854119419963460305183790749096903810803830252376,170823485809406165448795979555634045785,11463770077189449031098059525977845816056275802,63078620511414376583162918216524007469565496315466292417717083,11463770077189449031098059525977845816055751516,5122896733790507140323449207469894805967709302283466566302995116876638,116931594756549419416167121520617080928135386948450,75734508243050890872351063240655405687873926548441003296482172,769320587037142110369542477684860484978895198207566717,116931594756549419416167121520617188996933720499071,139584869950008977520706468079735414424930500895616,2327190340181238220532642932324614496482316014513359381678622968270755320159953799,278653097647251515546740084202203852819224929164307723595067206764352785376148,170816102091134330688260632912847627157,769320587037142110369299187792730106503941196086764439,116931594756549419416563297395284302822472968299416,6302274249008268135478191722126605453977758598360508425113,2079976650106585244070297374718987580957594,628645820816885076753359129316802999390662049307941775374252204965,459633710785446,255111390304658012807848871,255111390304693197179937704,255110504536683301578695593,255111389980398839637173162,255104896023857359027561387,295005646843743227984110508,295005056547932869278458797,16771559775290778841718197018867736110548280239,16771559775290778841718197018579503534567089072,16771559775290778841718194952544167279097308082,17039168717673146319423879192877058038744179635,13738658428290614094428230837541505400594129844,13738658428290614094428230837487455604237296566,13738658428290614094428230837541505396835509176,302259497341730125124559801,302259201869530588228969402,302259497017435767581795259,229723652692652837746598844,16771559775290778841718196280979956563827254206,16771559775290778841718197018867733910718800831,13738658428290614094428230837541505400593605569,17039168717673146319423879193165303808864707522,17039168717673146319423878012285437321332876228,14006267370672981572126659456921385321714508742,14006267370672981572126659456921385323861992392,14006267370672981572126659456867322334976762826,14006267370672981572126659456921385323862516683,17039168717673146319423878455169424676947452877,2079976650106585244070297374718987580957646,14006267370672981572126659456921385318224618447,25090562651481804792784,227305210325148883974775761,17039168717673146319423878454881187695940854739,255111390304704192296215508,302253001853784446737998805,227305210325148892564972502,2047309542882175151576927968689999773983703,16771559775290778841718194805204401870044160985,21547598636703309784026,222464194384397138925085659,11463770077185960119926540753041500912902661084,34681896691124915364829,130085109492527545680208283125493383252149752980446,130085109492527545680208283125493383252149751931871,20284499473737586210349436907480032,139584870135178414648720418350852764552595158590434,374782205314667648484762595,11463770077185960268520450864011777907107849190,413466503845205005954573287,93911204472307386032773347980704861188019944088552,372364058473490014717535209,1693689378791750898708942578669,114739342300553068690279681405517587382261146117103,2476109799566689499320220017648,273247490847768357578892273,137392617706409307196689888892396308508183702234099,93911204472307386032604967580376110740605880427508,379620269830417386161759221,114739342300553065038861594271099988579675108369398,295005647204026774894044151,3724034366492885696533619303417,3109858921857336197246878573562,939944692126130708801599395542592684539170477367550971,924978915716712340922230500553247692392878017756193788,957903624245652873769658029339521682620174516337271806,769320587037142106381615111306299659245146819578061823]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 2188148991580479474634630087569396951736893932653292337507022536159088542653542557555875481119888610452832848602679276524371839753381067936492282437208170143251992295013548873579357999497632863075846027202650920822851510432375681563041378760144966445817418145928567597340441781895729397079658331707244855076819260940752424683581196233852221795885615341757789307550048417075434432232606875362185579273272810574289501517551166860054639893356498020150535971797640369398562728660117410288843033790246338496539683554163821366690393876714571781527881250643632237170978735192469774055212535155846487160753786669950419248578392352084165564534092532994748330138000991772154258220737553537749110091517750042757614292949995001735324719260686723137491366946163717304975668959206659871598255643294442538191111504778304209192994775091490046063719718153853918638664547803632250499085124392856270806193080734052190889678429881488648115718248390132318736149537840964776245926209650536856676438248019293986341390240201656920002525804516124679199266479921399846944416823643547540999912538574573532798461562052934166213820041795993961353618968227078263568928263347716286511441099112132171721234911028681739024564368176897054944826980786218164838778531426300035449288098173270492894226375028365393051414620454118709717155446517750728117709178869976031300609676056402007787907503009866868185778932220513839951685788487783667614854335026009704960758281989440092252020038541937205466328267319731575600868977680742690787122310042358656805522235713194206367815537615808181248366654990009283845892319569813186944355547587938021653738034310214474070489622934999959070673263826320175019652197433661412540303998820342686646563633696830549962294578678602248143981778843196911627578567338620727026427959517526417771392473608646357953584515252779493128732076016285637017555623151716512476172133351261640311180535313173579764934099371918030697712241827300802571477352317182950193953052441320143523341884733145710688064956789481373430075223443035384834338878639329676837971077459430288673620619358545527587320297477301173070225937375910892913377800789917762922715822410261466486435724185785008053643665636734168866248003550494306661918954686297061601322309228612723749763915396192953968859561072668022508197475393476253356673408994906030004701653020843313828693309882940845577366313107682431681966897425595657157183482539616018815008099720557464321009772962396102852598316703924958780667327288851100278897207733475728288061198973739933335368262364631512827804627328083590257420205491627792091959940178101324634277715880537418456724618968290730321895161616758871019063244777797879158489028556815046998819643945480540548752850256562511860858212444445617126013581771311327074619117703230951768248049677933835029681586517503243239055554626237821511120468311673543015608825333931972280780131250318537612219612893560454288790698840738924229838693251230815076702381801892126346828155244401449557836014697556067143636218032737256866447730346514663315041068132234709592386535188269657192211652332404231051370357298455258411746040050789477173755776816818778330245999089486159826759218894706093427856038067041743725767053384119415227676356111955647871982294261403268583550839180627732946308190377907956492234823826044316536038321915889)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [769320587037142106381614952849974630716471632490685441,17119799771789077761059755188511746,166170619570022110782232962044387091459,2079976650106585244070297374718987580957700,6302274249008268168145298703009129788660241190977161585674,7552907345974137436082356355735389599498637314015397405708,17039168713017197500441972151093592596896769038,51628230647883041992040543982484904169555544291405929171543060,170823485809392865051170863818062455830,17039168717673146319423876093697946261117723672,114739342300553065038861594271099988573078575571993,18600220881570289939283017421086947794093958171,875220383130652,884016476152861,892812569175070,58145434444992562619423,58735730255351268271136,59326026065709973922849,59916321876068679574562,58736342854866250916899,59326638665224956568612,107115242533,3951620676003615913322891600935,108191343656,3991254102435333423181805806634,4209126711137056274081923884076,3832797777406804747994717905966,105505809455,864225266852913,57998473091917868852275,106041500724,58293620997097221678133,4090301396164705704361229640759,4129915477421837873158001615929,4169529558678970041954773591099,11463770077185960268510780343150784593876968509,34831632472702073857086,295005056223462562494047295,302259496584879069740295232,176520879510938501210072130,37044124912837280228420,31141166809250223711302,93911204472307386519719552823158835782104561509448,93911204472307386519689822917041635495024635405387,93911204472307386519689822917041635495026782889038,2545358267189829744468249470033,117296970165882145146114187170948891359505165050965,2089819307341725637199416222808,285340733216375388828492889,769320587037142104385257900737439479354820764157830236,30994592276389859539417943141508191,1128513479381113126919181460653246924840103798572573794,939944692126130708798354180288196428423859155030238309,1245246538158007004802676679081014494860506541674030184,62275151534184772271290170735190742841597754267326531539297387,76938461197027524595600324735078226006542929159086652209685614,227305210325113699602687090,769320587037142106381209294750751701606948807398941815,255111389692159642696115320,139219494725845688919169500767089969400133071922300,769320587037142110369542418251648898002330180605928575,9342862137705495622662852938697859184759295935756870050950,16994567227276085073140808199107662280289805449,9342862137705495862234267484905963066161951557907066610872,891368817851641871514445898939,6302274249008268168131340429849535123681162388431667422413,41966851006980402363630415080353891213178613708547313499198571823657149674,16994567227276085073140804657152649540790904070,2816296123131837457040772688269997669345065529360951068488851236035677664819701014,2074532132235850228654883381000079289574715,6302274249008268135478189693746992174829335613363218474310,93911204472307386519640293225768959986606884251063,1399385995750625550853608404650073636431330,137392617679182060271414894726194615625563156243940,62276402122381847314687125397627748308831718510298105975301612,11463770077189124512592760050893403238560425464,769320587037354459194654059362004638510554300508268031]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 932629956252519870031284940043997519502928108125548810443052251147563093452354098799738695706895249540222744202060795300020392164873547395870377631846839067902574088228341730980193418535278598283172481887532738412336442476419437365415115286313870671500122102068737881278237903511747796884958637506889874529070807617280681875661628533994806986271076329796286554568504535447277096754432962329428826366236905235849694934822054768484044357334500137850054736624981710365814380330999038364410016533109922890800490555447997436937069971884364813681361558097318255996238686825367853048773315840418011162959043139002038053470953556054124324279920083615123793024735442906671124050269748348711971838716945528366170938138023991569697459451515848334925644136629738858613282215680495728496960714821314607166765807400962609411202564029441098653884888717922008692695696602663472492185871435354844591251124235858845786436933544042482629593608953098617833212558032434897717297767542882664254894891213634670004437357487763894247971151414381618557486146496044831946675089228175547820556978601447033538295768012031488729501204327979325627750988417782399264830192123918012306150270660813753822916591759056776473595209605932863866821344719663137164166020083700664060434601942519695725956216268507624878034035393187754737504952120581003454732740050348373294663043934641916326892956147478188223013294923046204133151826804064239223435010572014576347999987671313741554495027573331290598080209050382592959342559549577125171150367567707147465812759561157263547338533776882645874138451005707042886208254415602084030661111259849185498366632577641576597949247858333773071075812109128463189343308339500928756503653532472965097130734889246474655164419330626765586119895135708853125033096254866382884656269126071477621916251326610809047397795100014630432069750605282371082747606073481648525155277544528465661115086667190162548985465417195710690565786130780245935127039134275587980260824902765949983351907709054233228003774085714660186527145354396325849696282522749050763416119771989917650604082913192655861678186597072027580653552387562082715958360396645050977689904626380841382930596634389122138099509254617666037298404488383356185773887741917022936341851557987788091947154359670207706339847284105839155053078568959583137705894875609821140158508441897173647479426275563536771219634713758658285020011691296679456884356811931744681979152766275075477520223739513596870996055980808374032162085209241855020390387512356519382999390079768795618127800421994423161805336796363442278613304252369356111900453601401311748916698968939085663215687681939620085824336665141956566456100843696984913469894663571632942248940798584082773102150039945790164595373914068052475219406411533722662767800421025378189906451980198940064450504773700447294903204584584791162443144992217778280636128367892672278839916551516223808683155929324929378202755593050521991680713515744522750246049210536142577814618269795414607238796759836442941528421357603810449392077458567219766298920524498168898415525786924831741064758166018691922993031774479878281734366736759594)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [17120235558119995561702483995649543,170823485809402533063184619708260967954,2069087614365115213238731589575816653498051,222463898119506893007120083,170823485809355382151774096020271490882,222463898119520087146653539,170823485809355381118576277305003796324,24499906451986565195623,170823485809355382151774096020272310198,16994567227276085073140808199107662280289970123,18778626843158534924463665660919531200768141262,61873416978220133876435663927020956448391767781209371660871636,769320587037142110369542447974299542129768602777020413,609168633980927]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 32830450409487136560996834355181709262845177424934550904506302305441669741487832446977161043074569653432261758168061154638236953230304325760298258719464413275042521414292263825211153844636410727215737997850808047267832648989937396414739445144099179416857253420747039606213322072848204166577868481599695593227871476973033288526932618091218682030308659645747092725753213439072404775429245690963915675041110852210485042004270481832937975532807878392289976214467336812232187603830174099822450786425762592878958658312098548210047914969869152065280568338083882056639204593461203175342516978041101249333588926095953259948943870024455851238413668644996060024169695301057129722012028787224370098622009981740360129189411536464340476613933643579693074835644757982242982853118546226787541868060464119995914295197701354521172928906559213766616374299348093710129146835511454247259071934346387255503078437817637652488274965763545545010626349560596631788641822283515379306598665986988037640474349912601002565551753237634121081478247826435846901730864037311613712875458911915944927860550034273767216650460209935961076624519774391891428282258450037864089134102410574166866285249476959510182304161193921341422689480790870583994829851419499254933931349205847982133369479754521813449765525254758496214471801167135972639463983962230713076934801864895360421825435905745899044231219049382066991664417270642111127881861935079390074038540514497158165050519426908392607523604427324512046821238127911986081232532636182058890603668186226756334429123253013701591611186091126150727717289718937027385547927786692361423936119038701878653356999239771960028021357928382426541366337123439033364600280080301642284526650136543646539116104037357491123852810365736996582899954670648364598288744543915371442058863732621127592090433026485509532675845298447630240454955122913572643386420747467349217557766677938528670441833641140794640188591496264117813768047485987923796901677738678483050642867881813160744096540530402056496377092491631340386471675965409107009213497193424838235702228329380927070648207499153311244340883445258730768095233861840404249111271604376917506033608115833388356916274366973588486175885259143151239655320753947459124676535529938875364382093128393194192552178390993529829718048018728468145176215518230360166184149981651706310477318317535505718533669254071967289144970667601968079226650745293724850465551535949861132804568475180119631754533025983945037167583438947510936920974657860936417854216988127445965764298998032155495736417893608275433645674553027702481374946839788856078287694213362680875620133345304887855707023342022067111100979366025165092927768133748995123091732338519992173168493122917610656996692421388421426937672060116960672045309098909215762311282823302619238667745963219639538994461536214335722516550118183672199747573641)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [18600220881570289939283017421086947794094483563,20852476295087326922823986330626286,227299601397952213418928376,516750304415836917370536655541095535585452376832105112429872965887,75532390450205083050063645411568863422706944499023471948294528,170823485809402533062644165761937992107,170823485809355377724375367742446299565,93911204472307386032704006413100323135482469542368,170823485809355377724375367742446528994,1125520324027859466991071361871793989848857444932610535,139219494725845688919110050629508806782766574070254,10526861068559426469802504784263791355255220720,17120235596805622401989925119158770,207406860680723535816400826988204889638235396534398756438268689687110728966556352999483903]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 425303137423979647367012703090226393444733810334600558048262888490953984843453398675236125003266938068302936743728267815399249802841332781584302900667920594149588631445927038482121765314152958611168524398909133664685211241842045664850000835496277816424941271374756005579365926635645911120534585320292899785896274076793337036899649911794722255312015634472634788732924255507510448595290053756332795119735829343545290630936676841716568642452467357587065121706680965482530012657686844660145081841338682312257358014158497963202231594591663771474915983107784537849370475014680796186252321176640894079255655786338988779338056243387285583351112817656550231876006542977541590771003294118502696102352271408696577248057379240604952426734953065176169687781170030797322039053192529102143440160765175712919857742106246859764330302423514884791050344300338631846167019440295410498398838449972950477887637543362425951646638885562603980189409754590500675289483507225817090910692162344018777244705176112921654124529238558040475868277877031083693960378687291235046306359781131206113009228878732773695873310343087636567253531507093835782616056320731093404270729836043798979466419346231859216408422590294337271538641498325137871734412170984903326959666072794889464798393416450269006184937437867135823232666897700954923127935546494371820027431331357379695404398821135555290744644379665796710990118462550909114463434349423787035080820352265371463236467347607325134305543774071146103046599845584740523511071279050397307489077583901590867125353027290089927063969425486606194361190003530345790067903016465280688309219211692427100267164327912624385214454252510090209498214891558289064841399692693856325093485077486795650333456498795116839931419344323896371329587575562137724864927620452201255060337837544386666154790802598597255653268876221879029813793553798594129037442884095558712965171428039451097368026402716095240927146044422246175390028034888201973831396389976547615327471039655248918360952980763149168362855227113514861406399482811585821921571553128713867134017396727411057271204369804511909173299711874062172181183084776142808384125403450003876108018297388440714213724277478131064728503101773869938350039428184727393889668438000029449719810646778549898920811178737511175221880608390066737101295759619287616796750008188004651058097052611561125129207639269807431346992549856019502045354783535338147727619265133390272928871776208201600356257292062702603432098923525000540463679734729560798551494878674560082331144930084824126085445841245578744117167589382815903728396306557671620623161645661257680521703267195479431912131867867788403884047675177715459002661157737537652242013015359180296943176822901529420316675914575072007979708773966351212632565916286309890582005138093572272126863532353083070472740594745694838085410354777957745886384453389739124550063748967013710148836399400265)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [492049486349536278962825854,20852476295087326382370040007649920,2292312847065250845270557686040872886233851,63079871144511342452458087834606388621271042093762825738414850,83769198464345842250060849773498857128744405638716283492920067,170823485809355381266330380482213964677,769320587037142083781980388989114100662798746668952457,3070196483124697587720091855754,170823485809355377724375367741104122765,294999447296371447202474896,8386743512126955567168937251035402503063416794354562231218,8386743512126866358741631415814143570966868680619649067959,93911204472333308006862772637788953732487901572068,76536726632083420140690733805185304443426186519213733170801652,139219494725845692083413536807026468969118746766331,41525220036702464476830237305236060032459847752469716414915203615245626367]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1212049547473604423863102158624742302720829324285256283489856970038708298047915712165786410934487496814053605498815930472230933335203057963122983997093652083354721422622589903653807178594822821490939236918525139519731878954405088323443692370514259805466742840372502484193196788260885774120338916450576684262007122125186657935211945818733323021583937963983473934400708842295651765538552798276638823707338060412178210109492564579829847106168157341165203946740744894930250154901203740449435510829465289898563124517102420844440426164163413621551393600927445223643642417821759911517387831254788960130695383655540555596541488432469840142344085640792252148633799365856150285008170810899101586211499442929094054029776230941749885069289015241915351221702521708275913094813813447402378931957362894313702696353045266680066685942013183014159799454172385591418712580741699806078580916360373883980111020571033383239235849298586597890404774161311969131910823509426478388205936298533421122383389789420854617860204640666865259992272143672338647548056894971907274102960229525573650595827029046026120163950823469364130213446829203564271271883308020049215885310145922612278101989417257579709343641573354180013372315464961109804702384435179694310458047159110638799238367075732378381004740052763221941901551012711273291156395755515442674608896876530389048651476293270917115299370712418134183860480025345562652376298870904902816888046963570143110344359666113551343114724750213680879143129373365681974174644796492858176828450747708986636156970180644743513229507605251209187983059413578695608422441722001020457730364345756618512648559552437982675164317830750716355437361812166564209542850348270348943048384659678062433521824485422601436879456830031712635001486921965369202454891408080590827153237970974600050209204247355588675347146519802183344063200758010670887669731099549665237428927558879791019318847741478527611116633005181497759590188246601942995359059250989480874973196052274538994217773657949300764308388774911784177339221539680383077724235470104259680620066908088084578909820978451358057089459911443620920739120141611225227869994967379202363838558244052597672446214517441356042946489509389048624250994405819072740496275737292953812795625643223710457116563441211413111206363049495603626667762018548911458765808685515486546102189462142647438063179935252488769099404797947142625010239656435006222387565241496549162666217614354017736513389603066513087798912126226586656428646732406039587012259404346184269142843931609527067184229529016964794216089693268994783820162173114511289276855002121852064216260886246833905639340065429728898100260706311571771098282077582463740704272513365622163785578765520290025365676963021128447968306716910849046951601768725246517313410154402320569018169881365737344468509031887548161646825194269824425531005)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [222463898768012043061455931,1399385995750239254318083012541725577014599,3464711909108924440628388118366647812799922696977968582267115727121919]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1109562691942615936531308458421573715587877276624368190557083100856410844106278039213424548088556617915099206636328480637209858808947720382088320848149973678563224092303503695079640760206448477346744986578712636646885850467808150120051472317390569226742975091994466366037360553509890948607350526854848693789693559422947778889068885925290776446511929153778669003831826122481752802341744257864887524157025118591752175986270387010612807983958629160629097418559423474349848061297529127208009049928056835346175051243635595600174797805339147637132083645058845788670315955969618523903962167298770699856406762609073881194429615814061858344680540752671981902518200441123462059239993597082183473500800353554905178863112204609385275024212556813132661023094477890457700489498932187915497084814574383347279822480141564814553296505561980571787453105452854136070120487957921467507123848186040895979654263026614568617560258110360085399862553744591526855761306622755022694719317207978062165071524526637758694690016371077527166561990562478839507198383875121138913425710948738539219018028245780587950806679672586741873305054772000551042761790897403555598499315744721384473471972118195571384049877226216719927477850640814691024519118874837645004094915753049602928961937485827741132847646509295015694436603590844696339118982589307598324765830486007637195326573815872546527522718118908988143172357289875182603187127919107398972314743042405652561009195692763701793137824667396612537891244744628090429417988656048182013122997177447836932549410965232375445349590310617203562050308306085068819165222484346810138451545833353522915198912229228275759343770827803730821929107951819492650181330242613429830201174331471806253867663860663230813027839558732456614718871186045713952346818694395492126996585871430989414185824885233203221531712283792802864614223494980523492647635266991958864674556890433233803329948396038204476640488051915214522901555616360069995303480231524495823465264654925563308824279143326718657292435611933472710119562549908092985751940908214316785335048954555298041007240680792544302934350527002516152339631162727308370927510708017733776958063240815567654404833910556334532543444071291602563512898779006116640280044802917742911629241956483182958720263770307971499264662090022140826602713460404978104925018665176978418551537737771481941666069760371497521584091679260719814073846774147688080121953338088379292177011925293944235447501595886808362341096292218359003161892238346352243523044019861875672620615980705223216057555613262935585220919405880233962143607325869447822753665447341045148759806378544186400663318116319464117991804712847483099159109592847689014997065618648613774632798720266819394351622528151540401925744074037106301658265467967278440207015299720934)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2545468297740152146285405302597,253903398769886071035774573977027997585,1125520323715523781052488380742856558088145377443606426,11463770077185960268520453225447227524038553499,255111390304649192018505628,170823485809355381266150229894680440737,34239787342707692302242,51628230647891810198934252422905303088743898567185728835350447,9342862137705495622662852776438582355250784638999506972600,7871666418474242318638839873763200782796786123673297153981,76536726632083420140821422837360456565349164035117566001082320,51628230647875732833462625845656138786560455088178744880197589,127826400556121983278554576127157814818046341600973613631459606816792156944518195390115809,51628230647898387937638480051371027992584368686403845832503278,7079788370289324015,864231978823664,2831225172277215392172414890772581099878926897182975720623154526819714419462664191]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2373379118569095311695186589565894520446960398629914095786545865231852213365783488708391226221840805019090998119227678655957541040969435326599128462374999209393324001783536840513365941874311494669518095783779427909819668333119008694274165863404366601810414044838310777193492403948862361405468951068737987370741067411057175131743278705753163200708859647193260468849536017362156881845650917273487428487755423805284972054546891143465816126315824451597224004518118379110359645761834724112209628832514846082327163672577142147336862100179905508475275672251295613531224877266984037201942087201812197287971947714756057193485118635820118598657410787259523934361469623182630133568726577374558018585852330754333879714372575637139700567547132716589010074119150160376529293426047529385031276115735183985020622402118572410678368346246105748907962395606360753078910097418914300737059843416104201804255018676712000593502565443708217762628511617087410330004285143688148370811186129542392975245986867658241312339537309433310338775108009582537296452300721217710828063602306646950629769624945231059938878281096470436497023413353099502764728995567553042320587403493568219662193691683784271910752181127871798583724301597257315995259187517006913783989133402017270049303272205031107504469932194773296931556952574009337381957578588894493623487915584335579985051141951571616668564818063358398173705708646178610065378626823021341287502627290176929861428633706463107355772755352728271524022405365071494577064224686544298907911582956302029408613969086533129862270130959354067401081439366859160431137784666189537270384051003765511234714995085531676605818145743382085910817588655862657264156960892150357655846274671631058502131474921913933356505853103580337918599945510010219212623398752090158387873157801761035032537530837935703721957036400053915265416016576478177342174922928536197001193687291520368888437851481972521808451519312856314819263644263760924215460241199229178208131297125238487863854566477831459000486786223065296993870846181900824071787853162469692193802394225939898500848970928215653935283600761285406980899005514019945348297925387060372306204892692427300568805798395377753820499329281006063981707288938567728100064585829194582641854567142091675558696774553374992199795625858485266380715609878884581199837092950871557374526027491952574317538003959140609196232780470319903950666721202657200669231768190242201570735053374250261258411017886161822537921275728220892931580309776863942981822211249586773217488486829129469713485305884523685842226157747127496110793161780882517378276814699577923263441633398926999913354869041648923912583813808747240661795446278063631795592569630984139165589410359496300949734030641928835873365657816176355809512995107581095682981542811593557390712252171859497562080320555614131677874919159676023789218143083297769814133598968875267975378164891914000)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [9342862137705495622662853019827497599513551584132867190793,139584870135178414648720418349377025026699199770634,295012730393388355805147173,9342862137705495622662853019827497599513497538738315522205,76536726632083420140854091938426860335215457299096211618164999,176517928103948701914329408,18421814919982044954199093726069486828266680641,51628598467781378368632067910391457454929479178034189706981701,11463770077189124512592763592668265387572785572,11463770077185960268520449388218145040456151495,93911204472307386519719521388283116229010593346035,76536726632083421835814176856497220263953871220867132013048319]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 2057419032276200404872561964692721725480968217981380837315797806324369431203531616313864656340537169747073734413236342623284912794821393834634787776745803661304980831607521086641413932794436560160684842854642180410952821435489297323376452662591989859296237244075402636247849098245712807668984483602158035909087720493077049997800500380450866566092351544477523629683595674001659910944758766383450079909637387166728317025837968774202948050235207063108562117990914146319673245847555454836242824753027965058843174517511410412032944074112190689967433980874868646165346082182210747275234242444359592925990929501061659811611431051035365851788597042737999993914395685863081580455611886132049623387634078408347660237490639034585490883747621612452837741173638092727728653001811946745781168523271820506274672621592989253413452238476050607506930052685433536457095335596238127726372214575014768494203902741138619504267450041103713733150872002327679425519308805319722264691246847221137794410891000918586149688781279753300724200693124173403503082535720819922528439481783616252171907568806751352502990176213123811295546466047288881555783743880382739435885456914013028411218476174841609808032352404269278415296602020843678714171991975237927945701224955053273200330186562975504953978783086940020558356439794108322888128388182967097494578439955194923980368730884247750278031359058483132033572977260938745714285602490557913300080866201961518463485531748155434913324666441193030211328760512350767429559310306879421550503730373130485966429907337457989881072298894947863041218469214045581586330525603096282580916082694480341219050518154515790861490058615349046183505440456465049482225247266734960502306660910579405281852442849911842241462378605732326377856159326209685812993599105485584312750713256099178473134668277535710219625251000742634940982194611519695538765640472084430153145742584806620346090404442413666690979135798640851766039086180996048133737572786704282744607405570339192410056953400058947990156448502126665450729768226455659894496824280069817830673880811882665971591640613404370669105716427701693134752250895269580578196316751799787417998840951948861273893168096868109811027178287699461975632797774227242369003614379761444869806359420459166691797769402389446257074186937104739304746285047902731934707274882817448402308537309916564722309701620049276995608584363318610819478389502300829059827845161993631207489211179222686988275437307243710650386932497314051956720003383361832866958241071228211908363964301418307525926125603236161351775387051652437196370570621343059738633499049950796787884913632738227376940075298602052511720212418080046864301148949589879940118779032290517444705896228138216129538891829922311136150746615825711278490823725608466586167685763706900504534507630339602464)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [17120176129741751473016672405647932,1399385995750239290590875169460221977752159,9087599114311101097405150842483296,628634369127348583836031674023219790188719362658276780550676443749,138854119392740870951508707627397620970334386287206,626988864570027385833250899879019751577786873580174746452850274957,93911204472307386519719537104761943441321556931214,6302274249010007729722606054115266543320051733960923706036,1125520324830724419717079721957959249111644070064321222,76737593887615793925296835207669034560755950986863831681692441,11463770077189124512592763592668265389452063636,82964478809119381243021938313949517064303239557646957876802467,93911204472307386519719521388283116229010861781946,93911204472307386519719521388283116237808565416927,93911204472307386519719537104761943452316672652277,7193267345045738539104180643315383950827874390917115316288904407659203629642189125935801830805155812354061311]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1662450177801491832022869598509323928633845836161528056356180998305545582484531530230631564277306426447547048082899877309669188926207877905316949512154861048056246684976653713857357934630192956933402880104320528144688787146989638032291051229759189684801549055003922225638066347885431449663415644352899904295301136899155236482502887189804937927470419710647640471313639108967138768354847716761685430332652738558409899256087973420662681565066604459634357635722905066036957399496735864178960016195699135832014608587149891605662040923733549856352027382322997008083012808156510188240492031735559930816780220138086414467477112035341230338656353210452100589193436775225522764848896930614367356203188717124626977223923232907482345144979508848007440619316133087577126523759072779986479762262585820402232418839145276452069555180733355223842849541129298849000699067618796569198832431464608157480769672891246439467736421376529526027409112481033449061063796855354843540648114972133769072780651614902364462100074842341686302247255990963369382121103784216067740767316335557371503397357110476843259893545831402586734310964123892824561613274772800947495898342502514547140434485738325568612422592104408987707266037027818092595818377036623634029601490022236945335050333051659630424653347807117014017630441169014636659220020016266116520709533110998037347113177810930234114037553968246933897718184175161261549958695480521118468301883079362686304785034168666004247864392710512093503614501017412787427325784713825884337971038205502491540246459872342488682206740253818445185065046923581976681919985172007953683614747576381555665413360751909411021985180265821419754636280589743634545076088789604467294212728759420404354755898411266104857885265254352608101350375407682083057361483431767101149764291680357452600421288282316021249517499012269781820859185446607208293165114349389888473924609437103421152394936237001496962614472284916348229246330359893129284526061048265222390679731434655868411937345447601194343030746387992808509602479463227402344303964658638759134235285542712801383354996852700867652359424945771094186480772700299877347156008605729103894886168149561518961747264504626468424736257175471550470195627214117529056804084955651874524181832043754563548377751576242161697383638188337028760702606974451910899210472764009958709104368188328464094946442041168290055930025943744343334825491822885731791528491345814444923521995660870609154791181967598674155700412921759697590243018621499148203146432102150279105241543656873158997146630085069181448343187726383081969407780803964014858780093002292257479150334629426108709966520974430329104126091320610043732701576194488177655809332520732741577511837023879912125283283336702898298190487383813643415137288638000292868282299125319809323004745767981286417577298678944923905733286297218815183307380)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [14006267370672981572126659456921385323056985098,14006267370672981572126659456921385318761493635,15254204378746530808671068377511052,170823485809355382152206441584499782986,9220262499551792808991414163957059375756081488009394287960,7626467131935700101294190837004894648956271509309930534241,9220262494436224513990196275593903482612936137423501817218,17039168713015574669987983105890995650772563375,16771559775290778841718192443714854079318390245,620406846340742553625212248406083719718698620982804774773739943423]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 4084760317767761856687337352479628521372776903930576883348224305792573746659489042705887512234911578942345415857127490849323059835578126792290905923605974079004046276715182076569842898911564153736893172962979214572247855422900707043664195828820363327828630367914076447579809387076921224811585655824962938995984146201139154253736371166462522557150338976974676557194725987137565843989983515904047607822223061898246587625427315564947980286001482024306766700056333971080974851636285885506721013370355881710934519877357567885423239002543457475612749875480311248623422646876569253646599076564142762682538195560575312199927988569388705242137503258049671321956731755298526483323603699907211688894873582047079364262006856310284461011555160635471510293846282381807229645917406107574891242661933399578195324545122481250792831981168418507699846821158041711379386047525329830799939784200494058596967636265394174782878571765353504237230051143454562638270631901071219407227184471909738662596329072104538417141322276618080496112357583335262933468719976372206755958956061421059865315160999877983319035753283191189877505417849721115063604401060510821768035095193258491443891426502104906359990869461389530576179150300299825312339407716554256683332982273129213065445976487845024805196675297132214227193141851081654483873761203345394462113646347322865959521405496920432653123307842866467887700451785757057388680484176128170788979312474376087933293392106057287795967898785055072747199638061732057145727247496839885130284196513976673742748265546118431892999023348800829070751488768211895371375729685060939274954128459571829282544271692216844546477154427061527663197547446375322822070122160356657062571186967424166995002900115738409328796155758048930598097356343834380771488422031374136818123210565952046177517464725851488257988071914347593391153796978806152892168306010845724696855075916107507848933822631458136253738039278246777174138110446685348728363168960969921474757778520412348954841411322025155022192471091711961564587384685801858247147260180981893225198557490580947177344820632951504353341636730608989881379687603136357526575030792638377871240037624295296920935992624340199790178563833694177707426135159240542241168887122367934865246237509306376293802053282171863407834749248478316916771905139077343574027594707978230517075425735587353639266731182319963476138565704534614167916444235046471962809405530367702542733941913558147723837864196805887386694223754598769546243816813135450466800132161397605457158318485318479076150875189032965746505407710219938323962576864208875656564195147242015900397402332101694158893349207771245179720653379540113003808642477307279706448046095928718633959822621200837276171290858444085014522342095932457254969986625131643662484075125483368424541906124950267215204629410608512651494977648056623316864727042788070040116042667622950921054556356)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [9318500860535317374770844869924504642902808491643530081989,20852476295087326814715604234827515,11463731947616287180275069595582711110810138364,74445774233431185377119003118363113213,84571416853378371518531233300120984610881042063780106019960666,691163542305554413437920502965051407363306903886939084258526263139,137757993088514786000906369423569982609197188904881,139584870097023587696541557604492126182614420944824,76536726632083420140854089945720711329177117738884178300827595,170823485809355381266600596459856197630,140248482854844428067619185666964551679]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 482173227852224324126419001027220780179028212731005155715752150385227266428359246948305377700459264459485717290180362937930822074244153989619157189416602800722082790803853897689316651810925793124377146905951312099817638801492329370377593039260346022071768574387878862555955617602340489558996650252323289545784122366887267380513247603177643743485556997429359619700857465142400924276834502412317696993753104413801748965642027445888359892863267992316735092651229727261843611834669216684909845479246181052052887818053159648660670774375052255425871034868006110106627477736327780362596693939269751501758501376058742194363930421340976816588458619029867271523152583374194489039886163751188982467483758391313031246015941019436135981764427236127108741130888093371016441291947672681800493220796724587875035430994498930590899673986113073333785535203623983877409683064279365799225061584771789904466201004657366466555776101576853265774571766412378669180542996163088704598684915998865641024823459947327466111068395094206483778409980285803168632740467213293620202216951582157640816279204944045863736703379997511470306561735401306789329176200513562835908296024963578088830482820698137059726869128243302688718246821097054868832902389077683154022643280130529576128966873991687665252910124337148284633962085763315962506924567178996301387017056047776047840808238285990322067890374860414618349930747188122541021376945413188084137377392958845606139696995252547826038120108866420989454911483126861848418376646904196553629746845113828508291605326988559053797828210900369723729110777035374704523590755532751796138773570414621537077775766111025492187089453012776737471484294700783690725954013816506487911894236813162535939012029311565348302816237411135528584546910595024223586254501730315749169879577664133353328339290654805710639886246119764816628052968689311606677355491536687916734102935051759316194123178408592199257491770519668984114656907391544253153484495288834860442878860084931520132373660164663004837666523367379960192381635046686640641808915128290652497722624097685678505684750034119359859913444197401208182600875043753139779910490354895700570952536901362506043253043516560961735519016640886954133415994200230268080666696362637581793092332584639293523808112092027194285250897439174927492916880271399281458690361901256930341588991704320400592833559395675312200450204017476362768353440388756614920832103135784937886459519717226453262957299885854917037182231011055147518692788347290547749331040994853778143967162398008964199406234314129248795913456971314182562108344369759148534560616689850921564906990369212204191801763668560875289967462117512950489407783782424551255880195085752464103249334300938992112737574642744427893030772732776734602138800451323447766119396965644231592353074265215660239799339737546125506425848854286527877147934352913155388896122309211958835533717)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [1143479256147381598059191139311192416984873214022481925,20852476295087326814770580622571760,769320587037349014676783324309110605233012079366469920,1399385995750239290590875403654008261343728,28382919959420309042147684485825999157549431930205246409188250857309108735]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 2639292037615577755516139993181353334941793304368277931914595235854692459695789843436126069471135735731313995053537516367846167008845720111531060961516365396863817658517657528066202734670927292646399970026254621348681152507318535253921475456893724021294037890715493946430543295703081751568852249961036234403579497006992393564693627800127971605429931709906783032822582872676419285690216012755059552406704797898207500886305635490889981262341999670669196750421006140502305616576538956384843748338623444176192910104162753600754110515661205982199652418973363425405564170232704282856783126575345987600933888675411503283923221422869884040944397465754051154757116957109570711875673471564834410258608032514224279468385442118018282356786572802852630169286660216927611552767101822169371786129800674562832827800197293517364776679392869356617821068913532069961599877868050500363608291038300253121614680880212357631922444496324321744141227407485479992191991333730937366805595001321804651948652277660106654888610445068656662507161029162582686132525766584250716029342706761097367668261751474987533151470320169585875368127990889138227609249831066284059861572490263661741036111420890690146500124526325836007305502641817179440279931207364413673257807005677314018230198701391846033965753770688119786561924666456981036099866869037730982264462416430304389880359433999504349593853518461458902353060457454654853854928820863184930209519227238239209655501133878192166519101042726420623678272520132419445261763209991047204101718726944489881331348176592315626054748732253398061890020204743689090131187238321887768380732700706373502206358546686660696189646998145500854753208600204123589435067150960777486257331437108954403005349322554452649664631099760885730165772679969407411758400490215722227063142541502542246763718514997034874906928274136117753753524422393854746020707923594639503103107228726005562122884345539869239738489348795854633806732587664490773935470624324737465541478167480829501510732930017081567037123117023390941394203439923564056687359841451820077668408324526012298439193870744416637485015800663401415334412678218818552676150991185379270284696467419292672216191124960310838817076590442928640947330093865444547687427556232687780246060427408349685362304242951027903918317660767797974479662835929667471064808518906805309292289597722369622907991237340034293576573949909563954841503108121164580586172440007252044582358990053814473471442664631516693755660659367220447887427358371875675439883957621513063241728798361914890719750684352350174615237537036579629960394578731163410344361249096107696303026607694805743468362258186732689980724022151979686141815472392473664457821985875803143035309600005091189181432024605428097261488819458314176032952305080346490116880393621119527159308430374684083522322672930670582)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [769320587037142110369299187792730106503947793156536843,2545468297740152199061963438962,170823485809355378167097225509328387068,2545468297740152124294366166015]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 45756192943953685523837861508282057421080414293249876989039731995629230580190056227367569403082735338574490141848570652453969348109208669078594997150763558035147090791124086822641647918616752661054484230457758857330916473259439633007686657317001756808958289884636130131820734272255901877357966784467800993995084070318255787655500737067491332115053953654798783454906212227515300467557568575301865662264358829314290343335387963512075036519278250650345358298465394623762022158201307599453695548924203922752088076400959904370684599770481131727612331535043488700285863648154433445218463579049299064498799770615585126944261890422647972026691371393545554922077156595374358556706213338982567313806000640075536445473189190437765593598293339948598398785479752211854704528330313932381533180849768441323395279017894465487591551737605297147668575604184854578417529405586299903553588710824501620347609457635218248879561235590734455666004400554231556387030768600549457963521597084902851488145097003108721140150439977513104877822782413790427755670134806627841559965251262843902652162489131564987245608948073327431849713792380083198596195208569497994855245608356252647381324499214142222893811870525604454300158461382549891397496753343497338942370898472287930793779407166730536034633875756507109891511377823504361739128505738640604838912060458284634684982857845264017307623844450585010336472436401386573368687993191415064136250189572251590920889394268450701393116741753535505577524578109201862489251087770828709383913686278708000843127092935854790674682683935559919765909979402800101011240685890905369716638183267185234316569742194979880614724512843370481348079409926162526365292734073992952064953123470396768681301749638174927643578193791119543058032017073660327462809297373538351609873991201741337885442395043224590442086863889013186622533525888608790692386089563831230255148526487563900160724354461199020055280856321550473249118847469704403445909894309720293859815588806835603829428967961282432066678887802444248933614639547843562310982413237025775300032387828124610469854377003285329210070029683295763017495058446994031882715556248434278134927223202266273164807619556078091620320018360989635284669818054793099459957197964558768128213677836288094896147207262110577535163075845140194852850967570690462619709367546835908446336329781384783846739906210004082347662317705491951725634875209863154234883249094431659476522556424376486335941061108014489677629167962608050618168553406938979649103775130848698787389752269736395751756252284642687812943472631084011884483183749803527174031979557673142743776180526856125673221948978870355432403829582417939668309679578091693524630346704692563242712462215992405751030609341093302947431650899377016903980611427486216344375730666181101600342871548836746036444677540)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [2545468297740152124294366526665,2545468297740854815579414625482,2545468297740152179270754139626,2545468297740152124294366461421,422938465467511750217549868286144423066947485346594267370140204543]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 512 s54 31744 (Replay.Compact.unpack 512 31744 335131039936132870289994968966250614384642928782607288777135231762737662343816087075107101309883373464865762330847927452647998344071084490616046806099495647289925068209251997000631145733206924321871084126668724571706288914220153453727158380158153152588182213269368014469871151838990649479824374384966857216194591866035932143350822016689904061871239675098825391199328693558471412688314844642282923206642384720241896552101225790866230069874325418784072871688775848513971461084930649476026783996049163387979053704480981640273785505041862293943857181921035534023574858864539230081325917096300165753350002740226897724731063805805790135850478040870881564257931763715648058661900622104585366581777610226295550893051887791494140467513479972993581824514325878290505360915638962650575043135046869106967402313496830867019204436557168508978997044074097017364729387392438969597145710272581643753336165351536139996336810450137230280485474369295513337036560265991531988478814773030982073650151297665353860136394163443053567694798015530576057091624325846641375556360749481097207865105405993084867510359151882782108149126981974758031828014178678932190734905465144129335302999304528682269698135451732629963746943257148658635769107668384006337081126871637729431386102882066779098208585716521511721787370489187318198914342958528750197388565230129941888285147827145161191093628516717395624562061220203961859104139188258820248603381576500364059908408781086506092400296699864942465057902806287260372013263463910973269747493791539064104913894366224314153129029720071410600666701479160284997396964304219928710154977952330602152278842821993536864458925911259272738423190012690461580282762089993632434940860474785301626697518438707287910620399867954749376389241687423752706101256181922271335529646527969429466035646709071595538807801714943876382731036398720043944433864658875147340501750887291792457947621758932678393814434708909891997606188532479435494983677208845835290338355636066882611588746617637102933008292443427229481250409086632268604055727014784197693458498651631846790392519584489388156906634347712316594444358959603783388153372736732899686116136169268851765342619898881452543736512985649682519705757596595874757658973161692770348900517468835600470848242425381379555337909166193562115115821695056102177436240682966935193223472964924567148636424520220007044507994418215554858095735091530782818930235763956909994589773081034339804195993557357629352788295886338430660912831783301560439293741724350041489682802490839009127003512287152793087000447629525099682569805972767251619941274817542970537985499302700122344943744450163168976086449392922580874860515053583017344385171892638274900690046612716956450568702716943455041788285337596874776733890558644367139925004253266504497321823235809387186946161520607375569196446322854259438750337968075464967398146)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
def a55 : List Nat := [310726110563983413610184276]
def s56 := carry s55 a55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok55 : fits (run 85 s55 32256 (Replay.Compact.unpack 85 32256 38971427044806470249873642699774736987974361837128151048278811325102729916095772071948650704991845690538692348543593826781193005006826888501294161438114240505050551761135156862832730495488673863200370146421302714631217256130600366007871467183378803677466057638216171628879053547257457928210344932784666704690190729082843367585988654330456517257710834049244307053529389534385365343808518108908500129514514462634576388093699905929145407955380955291007625775066714343448)) a55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step55 {f : Nat → Bool} (h : Good f s55) : Good f s56 := splice h ok55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 231584178475056931022930841176251886958620559884059414160439746720617382019072 := by
  have h := step55 (step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32340
  rw [show get s56 32340 = 231584178475056931022930841176251886958620559884059414160439746720617382019072 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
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
  have bit3 : assign z 73 = false := by
    have eq : assign z 73 = true ↔ Seen z 8 1 := cell (x:=8) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 42 = false := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (231584178475056931022930841176251886958620559884059414160439746720617382019072 : Nat).testBit i → i=84 ∨ i=87 ∨ i=146 ∨ i=211 ∨ i=218 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178475056931022930841176251886958620559884059414160439746720617382019072 : Nat) < 2^k := lt_of_lt_of_le (show (231584178475056931022930841176251886958620559884059414160439746720617382019072 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178475056931022930841176251886958620559884059414160439746720617382019072 : Nat).testBit i.val → i.val=84 ∨ i.val=87 ∨ i.val=146 ∨ i.val=211 ∨ i.val=218 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
