import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
def a0 : List Nat := [11006414850,11006676995,41075380229,45370347526,53960282119,45370609672,53960544265,53961068554,37387422306316,72572331331597,107756703354894,178125447532559,178134037598224,354081671974929,459634788241427,354081671909396,389266043998229,459634788175894,389270339096599,459639083274264,459643378241561,50583172648986,59379265671195,59379802542108,182526178594845,54981756096542,72574479077407,125351037210656,195719781388321,125351037145122,195719781322787,125353184759844,195728371388453,354083819720742,477229122031655,477229121966120,477231269580841,477237712031786,85771840229419,94567933251628,94568470122541,367281180872750,376077273894959,499222576205872,376077810765873,499223113076786,499224186818611,90170423676980,107763146657845,125355332702262,230908448968759,107763146592312,125355332636729,230908448903226,125357480251451,230912744001596,389272487301181,406864673345598,512417789612095,406864673280064,512417789546561,406866820894786,512419937161283,512422084644932,160547758837829,178140481818694,195732667863111,230917039951944,178140481753161,195732667797578,230917039886411,195734815412300,230921334984781,459649822462030,477242008440911,477244156055632,512428528144465,512430675628114,24430153811,24430219348,28725579861,55572861014,63089053783,63089119320,204530908565594,204529834561627,239718501879900,204529832726621,239714204815454,486040249208927,521224621297760,486039175204961,521223547293794,521227842523235,486039173369956,521223545458789,178142090596454,244117085327463,490438295785576,525622667874409,459651431239786,490437758652523,525622130741356,455251237245037,525626425970798,490437756817519,525622128906352,208931637792882,200133397287027,270504288948340,525630184984693,552018464051318,521231599505527,525629647851640,525629646016633,31947657338,33021399163,31410196604,31408623741,33021464702,31947067519,31946543232,31945494657,33020809346,33020285059,33019236484,26577834117,26576785542,22281818247,3664450022650534889795930886280,66311590025,67385331850,65774129291,65773605004,65772556429,67384742030,67384217743,67383169168,60941766801,274909317206162,274909316681875,274909315633300,257312835670165,257312834621590,257308539654295,556419732115608,547622564827289,547622564303002,547622563254427,556418657849500,556418657325213,556418656276638,538822176313503,538822175264928,538817880297633,279307900653730,279307899080867,261711418069156,547623101239461,279309511921832,274910928015529,274910926442666,279308974526635,279308974002348,279308972953773,270508584964270,270504289996975,560818852565168,556420268658865,556420267086002,560818315169971,560818313597108,552017925607605,2416735828444972180940004069563,398071263989953,402469310501063,411265403523277,25151356602514042871755059865260238,18580796880121712450221644263788752,2287973139692965937119448600791,472847183614168,20284826292332008485207446880063712,257528946741985078720139496,2535607095586705459667439325417,20284291498606783263838792694010098,31583672463447323906291,2535592585819890375165622128885,25475914766627096899847910121705718,25476618070120846589228300695998716,1393966072005861603024280109615997102526723,35568925878272918294791,421299991999875730985894114056278372704679270280566720515528003859,34388334222364423721239,75975725337,225978171193104351222588035008044044580,32174977212080062009637,3070233960267881539989504987432,103893209385,71143887146,124232813446966944188149453422171183266167672803636,301051014280030654671950135,567357127332155,43491332415,38960820608334628917569,3603249178610241859,39551188449896945848645,39551188485081317937479,3098819629918097737,3675280382221521227,3675315566593610061,3675315569814835535,39846372388271364215121,39846372423455736303955,3711313577287061845,3711348761659150679,3711348765417247065,333675922930111125498958170,31288488529470415245659,31288920875034642813276,336094069753274360757031261,336094070185619924984598878,31583672463447323906399,340930363327552033328271712,32173968282603196322145,32174472690159508328802,353014013965727887468335459,353021097515452191936156004,353021097659567380012011877,26566410312165589324134,33649960036470057144679,33650104160455031427432,355432160788891122726408553,355439244338615427194229098,355439244482730615270084971,26861594246142497984876,33945288085635041661293,33945288098829449793902,360275538129065881879253360,360275538129070279925764465,34535439789602838221170,120960507810164,129756600832373,116561923903862,116561923379575,129757137703288,120959970414969,120959969890682,129756063437179,129756062912892,47815474015675051315582,47815762246051203027328,3819501138447864194,4107749106785620356,48110657954049469682054,3855534333513404808,48701314078768254816651,4215848693592887693,200133935993230,186939257491855,472847183614352,32174977212080062009745,226526510551442,235322603573651,222127925072276,226525971583381,508035851194774,503637265715607,516832481087896,508035312226713,516831405248922,4305826106662457756,3070233959382329738058779529630,295012141214655439283818911,114095002016,88860627361,128159419940173982030434723,3477198968454582692,2416735828444972180940004954533,477541342415512129711968680,313127430947922561951928747,128152926073697919178445228,128152926073697920520622509,4125695326177268142,2416735828444972180940004069807,104429883824,398962198239209832510427570,309513495017344022600520116,102821106102,3060328026086924428792954491321,3119741889989765757008772010428,664306290536714091588688754921885205434817,110876398018,113021522371,5263591170488516853157416240474555842886439368,3369077396250104265,2476109802223759500195001864650,36749967911727208600012,102822351309,696982703330798934589699265315005591982543,1881881656486534708601947722192,19311171596153290128352630305919443,110339461588,35569376273417611514326,291386396917643256821944791,87048562582899218348249561,5841858906835460724707835458884060,4341894499788001757,25151356648453666738968737533628894,110337102303,83493556704,3080135061992547499192058253793,273243506459279984385659362,110874169827,84567298532,295005647204103774530605541,111947911654,3525939764424463910002217849319,2535607095586705459660727423464,29045579300823467150449069700649449,374188999774176999474284675531371280894844624387871222,29045668442177702254745893687464439,30830530399284500837764649860338168,309521907705524744099860985,3260986605536088570,309521907705489559727772155,2505823990386825315433569423871]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 13732072124957712359841189222765257004562042760273607045862170242749863792508509092751453166906651294272445526316431555778972190809607938324087952884170760629590084847644091438826459011249417944096824147108476802639405756285078526602162125455532942002427842298729837365136036744411944069745034223351860397748481886941098044274959436302306367221674741327851791604594363922575578274959172988318746688286715704379005171274893238926895976626018714532483494188175002551616237367149747935807162699438794717447941832057398315232250566306848540727018503923365001915339635314860457512715244479803031384624673401379873048500884554640910857523682817639865551135288583254945987679721469666388816438869759950478534474265125859077486127602136119945003957812180027999701051356115282319110557835097246262644798937834825707979423769335686334779695459194097531304790853007911894972401887111461081603751363796374699147675187327275125592973280981755221456748321699761065160304058577402324373993860701632485480008790720005756023764018760788460139233525666750213694921509786105621351742385666669141598387055372481297897096387410404610727599861409827621658624586998545129797424891028666321392148576606876900616384156006411910827715151611065142756774696481028924729253364257640277341171573557402553779094230067075758729883445389127805727028573284680614754033618708681111268238729858942181967331829265541073929491430009625171906260595620927160545412385843311871201035777750994696018000251419396587948260268087281675018477230995771414030288245739871968775776145962992940397454595912458070949080406885003154463346689135542193819206458091385878279647351338061524427018025535491623337949069281470582770315120185349491154803297180029188317104225680227032308390950645184401926620925979452743196415641255420877542911126540920071638085859515966369938744976161194281561932991600697079200430391413074628933619434996183423366589035394919966338466724718106213373957403907101570802415714742311395219081543103431110869628918248386048278550292628274215245404860018241168299863612485386570611534644736496611966183888342700020223660361197680447819197036947192548639017304678121156497362064822690244201535843101130096303754350804184739962357881284152554129286897956371250085957530113399565649969842793882632472709150908003197015008376480856362840161942151123524528507982927952085581639999474092591853794687396831746718746135058005963547144724627381718159793009684784494486910651988957345621267669644132220624037426402713709638078638077121837086031358821109785419434445276337079170289816443071416689327098739895716491895362116553363305140242057252771137744569772609167995547656636224934264856011193474690967817296445434046114861759292486687623497403621955272447743626162655475891958399175287119632145611787167594265819359891389566278044508433826827789553079174892317551472546871262609477202155038878673372061310554167081266345688129549010181142281237547530726553693771913320549206065983079389108754336443474818424072616507938426037335860070800566989524888739469116769333634845486456910042741988833573277741081432737181646718552625879709632006988952675889299740849975205210448664480649262387088333613688004899971016545979441409097202534798794124705053536288786712511030588640175027060517020460255372109516418395325820725163533430012924035563404408172312902668840262668139370970913594940477082599134977718021225176657640595976487899198774531369981319163405185976460906940226040287399527674492315374339193596918359099333387837793940017374784801823487780721539677766682567133517012970103279984178691960249771873380608071566486150367295308584674998413400705303949459837501423864082565230964560175788051311863472094730007173525147651414698420124149489842844369136525376039194342917642656055239409363886372388230512094473059132372957847715661039874978896647866374974536471629129579469607717106597357551464417422482369551816798838757952100919150154383946516526615900594557424273669624363940261144593425757293921941100110557314764539437560735408408952933405142712393178078966962920482929450912619633047680848669962590721409026)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [170161711170590016205490883751681823233,27585225980556892053241351174525442,547623097012739,112487010820,102822547973,4139814160852034674340381528582,642530209001119204771914347996292357755399,4630248025539219976,111950074379,102286004748,295012731618618159744029197,1236260128716436345514581411448730030123252846247350805,81092076481532481588218929402447565334,102822875672,295005647204097173703234073,227301668694507496554762783,3477185746129523232,3477185747471667746,3070233965875637697401241178659,24989077542822864908519858592715300,110873252389,116242682406,3080137487223749159026731192873,691532202473600847616202951691865775641133,113021456942,82955899439,2535592580064145896618587558449,34535439789602838319666,25475914766626949073676149126500916,3260951416867000885,927988508145836960159571448872895479048618625301713469,3525793483219698923553518916158,3477198972749943359,30830530399284500837703066202313280,28883389355890008686047255474606657,2535573237251032055952574419522,3369077396250104387,295005647204097169408266821,308311358446291260796277319,302259497341747723753034312,302259497341747719458067017,112486945354,582750290121292,3837508939079094861,3109856503267827205040684044881,19797929666754312224099216353530450,84567364180,2416716485631858346873209131605,409033091158614,30830530399284500837764638853993047,20284826292332008431080655447265880,30830530399284500837729454481379929,23204037341696174111842369117295196,25475914766626949163754738743677534,60064508428173338612320,38223563444901229498977,2614665982214546984629847986786,3070233965875691740596769231460,543190959198821,19311131982071885530319834742985320,208709323048358604323386936292168143471,3477194561013027441,3793195778471064201276532527730,2971342618559463272348664599155,226094366044209965587731069,168831915732862107413519435670656062080,168831915732862107265855296737073468033,1383071053683586575675502640647921906946695,11330118071775941227933719255681405331889820298,3451291182378387848310033660209839149897253904781549324824589118837394,2268179395919997801368342041236,268409573888082166668006037,3369077396250104470,939964052963605136430976316860694142766222832213168797,30992789678531565876414271964287647,1881896165367347571827008934567,11240915090981818735418357318105210205590655664,4161710929593569969,2846554257364849330,304684728561435145441514163,1372185341336703790170422766253609283883702,114741705684033830130734413679283952974391093236407,1881894954670117901830983160508,305886274782535427839038144,302259497341767516307395265,305886274782583811182498500,110337495749,102821302982,85080896363065286210804340662056948428,2991065041759606170366187475661,336094513483951640456794830,468448596136655,3297019801138434768,2436495720376259463445486310097,297423793991242609477620434,305886274800611403831513814,305886717558497969879716567,3242866625989743320,2436545287220325404174139757273,866424290087650,4161710929593570019,297422907862856752688894693,2436545287220325404173333500646,939964054390880051726290130491212721370134726162420468,19797899906621211475499256397599479,295011697808224143180108536,2232337407897719323949993558984027379045119,718444254030882932948745075926472785101810319791690499,20528274693980003635643154442097413,111949288198,3109852876785516261938224763656,4558137662456599305,28883300220580402643788181124813578,25962752079892577412450068075025163,30831758439430249393841226309341964,376077810209549,2505888062422049035699441603354,15416493386689754138355418243076893,313124479180596406437614368,62271742871950299058108189781223083846737282875797347672593187,7601558056544010830042012874763937397582885580304596669221,3793203039553154298817187156774,696982703330798953934873850656067734213415,3441152579250164545,166173459246060642724182800826098062148,13827670832345931437733634192648360555548185414,228897469204771529823324677535341952269141587677992343894380711970303082664790,170161874024153026237185287772205683549,308313424643772492255564640,170161874024153026236987067785613546338,61873392569053578320622095716912617945227818518568282826380134,25475914766627096899854511486964585,208709485287821148207919912448893031277,4594091676042728308,25477232090789476877842319741457276,4594091682484392829,4594091647856219006,319173093982479522598753152,128623920267084559830782240332973500826088066683782,2436545287220325404174138807176,29856974723800044570508589390009226,23528615266908756793070460555334540,4594091650541491086,2436545287663155348335030244242,19797949477422161223124238654182293,57112416776864827708311,297422907862720413247050649,409051884000154,88860824475,1119225955967157794397414495133,113558524830,2436545287220325404174138807200,4594166460014334881,166171187616183823482803831041543443364,96378262438,3555496783818219613773263737767,86178108328,24502240312974299003035039470785449,3525797111177821447951515521962,275159607235239617200023450577058010030,309522350535444721643164591,34535439789602838385584,20771693327046291377819240342885301,25962752021863400147132925538177974,102284235703,85080734083981416368874858088590906300,4110115682525797128192438834110,508035311670207,102284432320,26043881732822706617713087550493633,29938104376723827339110959797408708,4594091650541360070,116931550329292902222787623676381673388732338049996,3763646032554925964267913384913,4540037459091035091,170161873994442465294372205366151091158,393664356029399,37634798794635295495129,116243076058,112547045433650365432194858340601890102148108555233,3109896411988162897716644123619,25476934987603656580894705579693029,47856994942630209412315454837912671207,20771693327045553219814912639538152,2416686261896018120989584462826,51428221706594651033478077206674531523859641232181486072861689,25477232093217512236695176133121023]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7320936969918384893574682999353830381721886953360653402963049428565836435508214542748783795621548013982503000259460437240097755914055427432217622309773411767239521955345366444423495378882480247389308341090416390366252945649517164886689047732873463186281820576617302232951014106116918549066604342466745810467001363607186857856829736771339595965820819238376046253118445062456873728390216188235744590187192170513992657265669823081910966972931928522004033268140679212565638668983489650650824354506242980775585390247342313766430026950230370560925027613604827376205847693619044961847536616623274188296088886438260507819727510053037299058981788183243820357857600050328263714460363414683479689103724306733699607017113124254470244344963279299882173214026282493912099454421047338800952169772233988523570174086674732747404234495173060842017595784928192480834182813837685414743900338205996619481752692595619006385821832686856042948401425240701351086995080021183823805714670749124609308459055437142723694668923461875543528546543608420601525462539432159869357615682866433408133855530329433645017089834486913294778734996546706886295767804000294699648225902383884035516772141954448809654290925993157814108455195539444382386544790946007121165823450267623624609258018094489534157517649313410482737058806228651671434664801221487268176144600349573263379298723291064509635828235458432709752615685314093558448465137510202244898492564715764061174944399474264738783431913202047726266561320763674937833219400936733443052753863109723421551943982932607387860644149076488938992474645265150553105201335083398543407373681572645682153668126027744146880707189753933937258725157707313287105121807276689314056588365855189021417776082417137993864312641114896492368482092446557157775508191493677753031625057468722079440674969691615648304726352622038650428929637479319949607607874674769343493049116122951303257278576320440251082906374114390045317879930605901329558541603667549107682879647838426394630037439890457698157395796706490165353955251151306219267642203507542695032504907035758658942445700904945347385915871165051117331391289484489866942416564574659886676777680579131286889366396545212165008475511843834196694126173783952230524840730762836758711018495150742852695052722838508229470534479335796121821282249934801970030591682626598025927529353205079951028766959086700635275387257776934791685428201520390171076213230579709285228028291039689078415707793740982332865377629190868363780351486759756665519929328914002560060892351138080877065609453729863362822277472850285876691810450345599740639497525701001501392862556113678848321536284781386633319746347149016844824418914043526730761895457640662395117262201467869459789708344416998105923008834065439873727803632356530568634534806357521280834137917385856000667717894683131333312887391476445823269007808855650248805954275294410053722312786072700329066095934068061728274152153922040553906339854017406170485095967426210801032907426956850347107806860889873374405464735909517774738746122896550974264871000508504120998176388026543537476226226401677642869261890544383258695978812840947584183741500685310659358360596316110932311755117574015488810999605525116194831189561510757548601787281819587418771676594025008825340467566340329868859118542161348432268356968069402799744625407317367284072388052300566673025146777104626618623208546356218889312865306961599971299043155116065583805947523322155233218901615447737100974299737)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4594223591131091969,114097165314,2232337407897669835362641814524131607483404,4961209466232330698404874545913590553294059139095693640049021644870714,2466273989134865252411707167805,149812393067934484545755346517851862398563823555668,1677077011328177817412639912487752722977879,1372184012270967280874837172089093773988953,421299992122430478021751213771386496536265529119840706924029318281,3783299521305122776650426029195,3783422831886387513202363536524,82361607239488852466104801426311365337189285754704768968070293,225993749361282433723348446325555238043,19959772941322316947979109538436255,468448596137120,4053716884894979234,939944328311675563910648229450047211933729727422829734,466224338867367,3050387024349290319090063152296,4486062474087044265,18287661981695822283105577121369513093571712178,128285998612079783929757094664918701250,4486062474087044291,25476618072538994457226647624914121,3477198938120852682,4486062442680030412,50021268029827735532033836625331107188923942520698495833642204,4486009690011669725,2232420494546014686559180662503438737118443,1881881652057082074984403113199,33588789527185871495945218524878066,33589928442902789144187557320758515,49418077775947012430743392656307440353663179037991481978033399,4486062474087044344,2436525944407211570102243235067,1119215073272697198016157259005,309513495017335260598801662,295012731510465797989471487,6277859093583084217382371959656943136297842415769279173988,170161387176995477217092767517401159015,170158790503614345100729355435928196461,301051014280030657087870319,36749823792141086233969,4486080067346830707,4486097662754624884,301056916103073189237757302,30993433484731068329155527873435005,3477198975971038590,128285998612079783930423636205862557070,28272909954651923556366390865958731208198792063070502804340236031381378498,8311326899219636593814054763463700284433456701829586219582694791622600515200643646119177876837887]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 127325457986998829144145861860319847247029019294482944911639828969853236500827935259065755532449327946961051512068434598553687193744994669667619600067877801545876227406022144148683302914087372704998533508274001757561429593818142002281117260809318009175649067751519271290973663844101225292290386120559723661028981899123909483848025080282506076596048432558519586195342539944957222978977389228892710474341397875645955783035777815476323345782512337218791377202458107896596897868006114978405505348994100751933092164762414463170199936523626700776934631847884777179421658779189709691266330442373129231193019118585359054147741211371368794276040573863855429143905378127882448873181475496760660924786798536488861122433858537099441368578624778549745445575065379330273586216505961744030503154750346973919216116760861168522047537815822944550769496221516595299407004521423507034396403670571987506056901622330962218633964441930500663371011302910327174571498909838083290817276973580370232535093640145780413888454796848858484303901297151274051365053317424176622551597136275828413027448557500295452109916331396535858485998663068402656208262699030822774705116740650385749256383094993846426663060831226028053672751616017289958985041460666701266654814062872324541037553146382785056238474319071268057890324247202225951668717329061326134631990920922332232591274516610857973415721432296759898518220045646339865179713834304744281357181820628074956800222974783817333837075910550723869629300257652257690897473482559486330495028545932672744574203188048902888691151093942562737176175001727358696374320114231682078039164696844770275977764092262016571609890688463575320643432918346016111421219149797949221969890818291024671755863196095524180404082519522674045456461611424758436826417822908853839032248091176282675103453846812760325907773304041297178129826704154366865805480999699597398531957508545770442020063198638290132790846079830138596456757926472949100895822305764168131502671749064915628078956627455384290662251142715312347592896854795175681719458269890250304516705328664368301859336740995248228457734980675435832279916381187195592277338204133260655972775244676859668557842917777626741794781971949287527831087641447373269544162444779103158253009034241355850382527156612930308029475984562077006417367396904882826104498207677130104493521631001170593697696514117614643234357468461037784826449863662774342782644284050708780333154230195755284536088803907021969445229771433302939809722706999559171398425167378234338158841757817139292294483279463170005483094504634771580104233760343349303125732199968951246502858298697968268500269503776923196961329739820327257678376862389896388456396809216705434729060875608839821597880768541130586394128267194434338377466040450598587471975456661625605243294493764299324301062094575687526759613824633808731161461152538208422507318831679782396534908778734304026426628600198075295814035804550575608581966)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [93547077937404127617660782271642276486290288842355,1881891328335381052067500725881,585861495529004609081195097730807037229888722856293812570822710920,3464757984442885595809254242977486472979483192174760532606625105483488,68302419788364388957970830670727492296734912292359671074690796,92816327118750639535465432099671739515680215963597,27167875568504873418601877213509549234361300865401971560525248524665362412,57423701709310444550802174187644683075079593985661704198739197366634700128435531507788298073414757142518151157755,62274685526819321478453656797996180621294663919690046873606143]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22807500170361026670835514649322281610493010054813504224989275229195846207032536853707068075985254581923722218821628312769531283971363253826287304169724067346335565803413796424837451740640737113086635003695153055069474677447165231319068427137786611464325536681184592645533504612733570626649605345902624398376279160677969183411159831835017339260530801546600901299058146685623339805693557159093684318774184408874611708943000732765226381010097869582684742652935303338148327571836948023737157821939433302560718470911368317535163835052302691302089887976085641063581760989672609779650840181289957220875473646002715520830101498498611874705513285019546059130548130395745292909416783708976936302846871808552807498244520895198036111168867336890469855519744284708256524861094227499257752318631944661506964058136897866198823557387380576960627952864070109263939260374564504491891624045934105445395534327321895106888339708939593588200523353255827669739453708374104858644971764266920266908759372929137815595199579803708970680532769952685245089639070311936421395470000641083628713448377469590939318460803192644600954076946861673896520613180475178254831177370293034429856498393021252465290760186926667234714952921153880285853839976597832651923948036779587660659736183983791975194224296838809948106864206925079997688244259570561942465050625834458462216251246637130535412910411319131940317220657080586195814137114445913762437791498555483447938402490593484285812998953376899542020335751696503265193405679913593428299547876238958707135054341508387119372816409677818356818059342109982191091974807939994210629973088077578994888507301041486151483924799648675981175014003040991446078166534182121519028860126968110639913027541089378425602161985273658153637500689958715867457952375295265191089136484170602833454968530424773296214086748554361026753664843546196632953002181710530823204515345254335581046692444477584624750357979431318322510159648523515821498792844085246667839134316503293895345356897481279046269697820430396412564950579653404475740588639163309093390117369431558217838193957743522077360889472810041605208230543129290414034494862857424422441027676516841171950866064988421166764420271931851859862667834431481836191596096312025065667091634049081229706720698151528138821636967605235313699802413351962616008485683294624376766636501250727131450219598523451420682049657328565259238707500437194205046719101239218094211085598061994980836223203438091515788065873159950868830419656723021842549599272805924968363907887465590149315589861498384650986814074808605727689877038066120725053136734336977932936001017977007561054658850392641017408000041041061828049283370181043954630268914062078847675917445208192308246833020108409626599571983597747328518349)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11330118056488115177669120129354460390097328185,33914447000181500003836463190284348,2535573237251068093545417578558,30831728870314512991428171286353984,2535602256193069019409530918984,2505820363165869924273438300236,631635859755516942799583328910709858900048,154871369754823090323341971371366717533,29856974723800339285940660092442732,9024255683240382517058891347349312962761341824216674834553,167502525477800362327216208234809530491,92816327200402456211434846238802585491787050555526,20771653708129330570789386749778059,93547434907234274880213499622897287332998954785154,167503093424890599386037849567758784899,241813648722548677512272276,139584379366319605018472576886918203360150865779137,516750702839858258483864378904565744916475013093547974044685081029,422944089922404955139496875191908966362740085860207696574447786484,20203191574381373314314104480537079,77466367016408411659949275638591040343851381135871]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2780982409168298921775154550783660629428168089370358173823870865949111117910285780717412270126366265166032342515844716791493928663015744453297092417151704888604670028594751682696406312415496949180366087749669004853900181495469228071214289525905807274397351515402523419384983514618996913464517561300854539069387529632901781902397317137785986097218568427676371322282451479756963944025064182547658392311404901315150133169467764559333839990027937365018611285582331790448651983297830613291074331956361589368526026993372490441763596046594765289503390420643476026525610546311818612489573532909605677555723699157600258245408462156892559322321802371352252387374703225904716168974585037907313063537923935493493275561838727268030415953286103208809296074098149665327431687499783847259332561357796941845674834373770204214018645207342020050488037837900618118181632252819242867483565456655997421432320705322831413001699698213474091757172959989850786711647815115034493768482826133453655567036935421613933305351986690874769172723478971650838348129054062803150636056093332954911040695631579919697235601635524110411364425195099785106276394773216522737521557574712000770485777189213048319788730205458174157145543376191015884585236875596686476760603751642266991429834176274670050693900849037654240279274412920391506086721883617415359149101214866066939380547186459233052703421655974748771991003258511233470597093719998487183097354845724168638688946034714095512576154018118064816581634015444945732822465269891068453384547472990283533233566719412808695630247870066807380941999298698985205795545958471168459809838809852400032545832582795134996985881015366654670384283494107222607755112490586701828330341376666748017717940788837233901583020389207766041230096514138502436659538074367026853671086837064444248000982508411569428958800531403938098864853974689899642304764406769611621330863779769779935997917692801632989691589605834633114367262185597450289452163396282029732207393143764727685654461167897687284624050449849079074645468984581170395751252823033613791546541627698407547934213334003154297019910305744164996300656402366456324441944529147719986687247818349745387780739356675132852477361726621312720426482860229423670669247424099127594471699433703091972754853332900528568584065354610424966543697021061564330357286452604238524018829204056157466927077906679569683570632859623513340472760433127497948142645515203115113384551630408222852761762399343008326769029344768936031132905953664359416408152209210311476973648879761242700521718877206804611600027926492126802355354483123453095253231621409432156410550619735414119576413980330120257477587924143175203645946957482747137664073216864503724378816559828894493574810504513530385255036528325290654005809706014065030340699690800591943382660161332)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [628626332745057650093993844918545463896231035613605250200864463383,2416686261896018050609565047321,92816327124199146550560961003454959319954734094947,4053716884894980709,1119225955967157794395803687527,7761356311791987652208357748317771480429927018,70525973893202126464082499475122044322338947111571,104967150228,1101574717075442019731957559558634518785227302165191416,4486080067346832257,6106198630321674572113060722588830115694735108957434977254,70525973898685192352363285029354305744335451626472,127330170330365494590613022856204893828445131530635487381698203708018402266239022908480511]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 65863813260264981666207639357621180316945954905388412774880184708733716844057357709638488490399571138238683680867058717127822360154288453139186126392098063381006782102983744482635008974553105247619864612671440017783190447013275244902175931271862122347526977905262143839532415172753041187849244334783094227328508200604124480813255318018616775730414255893120399312932058053388593064898092830503689291541115698480014379328718597128558810549030173106612617559970537327943544669197701580807432904237531655447165263697194126432548119539278362177643238080334541144728955771864485652055355070133906387457200673870325618348019365853005255781975481438102800049076942507637129688708679294141493397663957979974893095999047002600785627920712717478861346523474873876726456176619667481212285779424257378511050168356393846465119510727751608131513582668319547976282058500090588989085926914077190003553713866194783308506354760261259849770369116546137373494516466681990666107631777373040415692965263662023428416153451025921604185569131980031851502591737068009577802697037464122057308520572968711089919776725185103926406534411564206849950205862105686495038483355265456504125182368015673216173765645920295997896719698454906274584547619967075351608859644341076097416299668591218313619815624622903175036746078304456486474738201558904226788457602148617514348851948923810466185160567645597825770139829278524146499651155183204636473947261230785036609374851799609685808603423832540571214492210662942335002617352330406782293375607521623815883490051351552275583610955052379872005643228746773114660184347993449663248686099492914875619784200199498451431626700582266930459292948282542613260478789893039272886857126959783179182618645552522030798511976553250205012258440878801344159847194493922305153257068750858212860457717443624343950641417595931544775495426449973540023527830104704614374749437430376112912518216927377113609097230325460267001110277424533077311714244548732471550815878834535503571482883439670915465884271808553675987443381242476373419382211270211397924778784927968967067679603652536413962316260585850263967324772777069260480684595918429618589001916607144912650226306513567717158978930693769162207006879310533525780252692419020156428258717727216155670774025421614799700080056338045677491468791606411013715452543516731231623686508289282186937968878379461400173586591083566552908503663444133895291733924849016868778317705677212996074919184968901229065869434276674588905524810720568425943454077949980417881126187642136737448858863861142871320378869557818924089636307771986808904517513832152249301787139556517696262458327079356164675359999873596532657062135183198248445577551466649754774300396073167727646537932005876482127064727566516000144023887802332981806631646007289)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [11330118057153216131660267066269756756441079012,275170398715242334524047754395171331302,84415876667405124492317482042158128388,4110115689610211649191362960646,696973397761134134749593911200478653750536,696973397761124231229279628158279460756745,297430878405763610013015306,4053716884894981388,112546733174204962601958826119374435538168802876697,151276303485233201799566492145118603308347845680413,1306842482686674560739834924410255950454048,30830530399284500783604893213957421,151276303485233201799566492145118549262953293978926,13827801532682143024047942046662374452480253333,3179184782133857195900167724438,2476109802076023400422259465623,6228798283457196911598000962018822340217983076099633356261,3397364706222265608236737857700502442859876131233859038201898820083199]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6359497686217958246266051322063541228105003897717038688930298585211496508900247334382840372329363044847535719336273373542494750236538560870691064618296802324097819254318253571136854613248686143490756757296480353164402212634544700365647942390472056856375207782649803397756570326021247440477250220803628094850473498542586541843992077057683940324153610191484809262648214088395290363735970404935966252709518416026905526569939801210219520154277621806984602841238360115713213551169788426629324029032425168584560780620111700628584684972415337246457650678234317641749185222103960838357839789039351079205543474811260009355200671918862349286487868754814650499353286251970185049240693228232905277508616587370942450975188431461225520272497035630266036174747269984388453361094562341184750934326369443730134827458457486417887059737108849108461194382316263049523916962452549071898144339381835189952456330941058990178403438891140681174862616672961181574522344418929721757181426534669517341331877544375088602501448351306470234605229329801641092716431879421734357693217544770120296130822685547660485314001712516537298472645300277195562482694521081442999106220508487439800789130227671680254603178878762594202992539964960420049763358767457871455853586049475890073373221604137035348581480897523494377360259056687236835991071330435271415847590804994003303775484088612826593495560399476871007764059682370193064616778888788603187843500783705153828900169100226364266213322768540172122322497524956113177600157467286760606151559411837611192617441166506066254564600766687277405785557055575562997228116139933239696108564131388823446126626940802268281907890406651869036985145923360613982625374253061506381524996449350715621940025129640153963480465814166291616005504194053497816303212830827224922489630059437374020185575981483768361537093474928629877908064481399912566241447835430186597264442132021238053905114245755125271886365829637260776556395265698029532828143410248429423349092522186618564361440410225708163421956246661669967502222571817385008054222557290832048786640468909776976506348256545836258766815759744780686642141119010088523944635570879156987742511736349576851068241398016661050320867594774316439993764454590641510660494461237808777417900723755332578775617263703042316100360821158041222111478557852650673327113156742872878090679344617350271146647787496823364775261575220889576219569784616485403006672762933430782154383032502122733304475483809983598932902136278074060239129474623395787192059831621972491464443849710540564949676529910044385231591597104144416459416340519307338508418126011416346392666697305858755319602486927681662806275009700075308688545848447941639292393424159954309655072447419945528155508758463042791912736768830198541556668547084601874847946034346346761755222701436962600)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3268298328418490935280196296279,1143477796072877626981681989239837592282269263278841441,5665059031234130665423914714329628195502857871,134469436172808501337217218265634809061178143678099,92816327124199146550531244397883012120211281583857,149817298970519370089840163769600815548550406905614,760351351801439408541545919646659240027551688239259434,3070293205454462146271476522795,253898044807969181620760603019122351923,253892933046530586921427729203942367029,760351351801439408541545919649078125170895008952655693,4053716884894981966,760351351801439408541545919646659240027551686628646811,760351351801439408541545919646659240459954427339907050,797445375692031144694558696061764889564349592635928382721332834114995401653437414150079032181602619498495]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 261410533864107651857517903411485058083176235084578642690096071146499757864367094363012365475757953762301788787680492417195278933907162559104952891948744388253199919095923905476702756233883596945853390363749223915904547315218514365271467025451102703149965643879717203243966245717180178050789786510376344483081028824804609440703528508293595615177156571703345105056580857010875513480288822531119219414005505791910105074731412725452969943201578861058888362083223875562649134267784775065657367235309733453959064257795214312461652071106042594559368900924305776762148972771972675255209648613787090717430473722649813257717265098893035064235690591494126495014928636787249219378330946005761481664541375051799824118321782065335545664149400741356242771678211041187237398141453793142802806460910019988931439819006292461336164991845964853096625761697897977685946215572567657013545265180788921352051559542380077077399062713339188000796310495741905643406319586276719874382010880240494367024674444928043680738902476085849404079929914737020292857976345012365442921490503426846276289606567352455042765406436524111758057778561886887589260601679493331865768760641483626997738207267052359276131665134709357321181301948712925766391989300842619863932161724952618313100217380479895509211109967907150058661621352556792319204470892284056975762796981915445331379558161055585999682966537801455340936999648945316320874476358946085901684194047530962291332579585201063182016953155952333854309770540862309600863774853024469969941260532693039935367611198740083840123760732246500222131292942862580593418150960117677720728523404624442145837002871092780833752080769707293094447670052254473749900267462043338625644470606794171937142489929375396775465830140130180290178952015910851786734466377819861042827275948270029974135912562036654887348266879702100438080913090774151126194966757732522059189751498077232883185011642522061550196005563047238201313238318796187726054513864596311077616549904212431163009726916595987125026049930286845344263822110678727209139931454444620244631452608093508057432761888761917535449887744460374297678066573035843209679941584733671163429117253975379650025278781550860781812243182288320641479838011130186215867661071336713945951856649385858386535087613855022547643852542338084084931171475210083693126318734752924235612268788288975038264564415559077349782186870961096433905326517385399806353193685996551025130836002116240198529845060962907228553846792963769178504740606699472859380728380189851732482855671712038552856187501829131582979830432242356408404070116138550654616704012939113544883550361652565665744220243571333563642340860854760356420381679989502498668942278933808717352034133826101932384135227601675230282927607340164979376744)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2505892907718823536585947914294,3179184782133785138306129797261,696982703006201152764478089066827624718480,11330118057153216131650595659712839723043430644,297422907862856753225900284,229719520423795522978685182,4053716884894982400,72217829634,6204092743360591582722022698271585430941765563679268839716,10304583255039891482117840882278701,404843138547801107392705845555210451255426453574902217363321069902,23964588953419198068461198022165167566437977773773061923623157832839078247,297430878405763592832491882,3424329588800167656050184160451135737392146626774960979107218962981249,3179184782133857213492353769860,696982703330798934585419080196373282267527,51026487183570437082960506184650092354584724950158881337025023]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 749030891776909917052881895309994370820338258842294186196702141843729502404236593326579510852468376745785871936562257244970856651414338323372156641134510573927141067341612566715264817424920703035249788052355123302747043569207896191376934760182163507418090031066955693580151179033869414488872532988665286492405514609689596561333792301276558059637092158395176356009023961281693248071326478718585449682560351312263494677949780827785413215909891107499788885069360907112575479810331182562130942973661038980939251472272335450817336953778666832006179663335179810778706257477631309921292053862803439518719316482342072822742123665841563935253932381889611129526271860732401891753040162094470512178501666810200639140929846971637625014069024350583983257965830502243092509251298969931142522388500645402419404448393581914788338505492107140269177596398922646784084402207066342134119932402821748992189830295604253458406317119218194388663208040933083583747871638015056152774613941631828800694316197390590280209735755782282686965216830610987943348641874003652392727818690421372938882833600722966374212166347712002406526650985339095084984654864504871121177567489642087340046779052613652056356571903374718188741109886273915379262950109174467695025918626793557279531186248354052038264407284861232342300022037845012526665166511836481817508033826115128625214482440877429539450347925963287860903627542555519864724181709812467322701368341565915616177631783066937754073033530259938892729801606434358919905421736737637083110864554927926945661757751264536591420596385241495778925631979809647759007654457420994352122209585578112241199467064552432386721502888680083714408700807097397364810606265806752095777938001514602607254324457878466602396832979501609673544398736616611614406137355693179906750479039816389232244162430447758213942394152578335129931950870743046783055544138053854637091557864402258398203381189395561659946035963877664203736171700686035729947162186403163307797093786009782519561444693122556044224164176970852487975654510192889095830710839134344872737922828932922889877589253757465351680285542673870596523108793602057013802788519375703726999691014495958865687349881299281174530861325890324260767761492288966825932564377460942477673624470967344768319297260663618935495671479083435724273881429457173719356418019515734543832688769097997481384260835299486709707520349146553496580903271914701715698120633651803544882905576742169148110956563591868278397886803199422675351041055039075730653158559977246701420502478418523199940852595085078496305515466602475590244370013558991215446587573599631004318128255808315844123397419803896270067242304140757746098657011140224372231406581971856732801613399944056289280173840440120744542707403464908224)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [393664356098561,229723061964437533938622979,2069125490060475894263193245118615711457806,2270637118835467033053346847360646089351698,28884409418483708022974880880403216,9736121175700384762275386838557470,11330118057153216131651804585532454352218137460,4314009474320696108439535576186316461860855712545134941783073763009416,642530212165224627797439172829179458298846,9367373097124114141694757764565954662336087451905077715966,2505891698350282079590839755775]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 22611513216998886306233436300923261854453666558997618993917582496256642992534476469263733022065561195185594253870651733057435733556549116849631144548780905619956114731672839478882760310970847026304184653305112528297792714670925183972357193807272940425168180734924007908681870708721222196652504216204676520403149847622233447523632075510350039741314173960666271221065259784564473800954943926466436864138431051419300631005645386459969596053378369527234192003558912659716950268438091462632146414091182669711860217899735816280058620146120500967808435275616013360406484695869125421666502146137749664437327013960462311153038638433283391917456326149708846301565384619907228328161589251809071988100626984261104411864138308685266661732539606877049444994776204791044502328794977843557251189258247542948122864882141871918332396686959183618611744945309202914338061590813175070818309112001696071175875071890122778437392331626661733555924085565620860640690932308002307939146173095304179190187946128274464526578452461305669401926082770685659690648797341737970606426807734461422851244626971992254046720921305657163706135427039381036540461012672471276773870121815059082181280088688941364118655983949017908042061116145577344844368630333835561604485967279109356761032275738692244861351446885585332742916963232214190437077458509968212318007323869655182036109655299119557216184924889277639395114176042508072512056660202836090545951236220150721433821596416219680232292345439183553650797317085823098714216222764937797153455599703100842185436641637548053618321753814319861600127301088640247164558901622447865095630739557627676158170919374006258787263274662569186208608514749607956876750118764925613447192756134054416494391194547230717292856748995020093739239406646207135285444331423536623457311611993707513859191093838866528629671101255094382940163645330621645085058438620529376677923925567593136606044948470778121834464222911883961081408836117020999422902026364688699121480196671704816999611842812794633273127113836828669996131123121600053569281470456553469468825182663585400715123315523524905401711945105241936266837779058847220190801057122484813983755596316661829360812119288498585506086426256155124309289140684630073174319319913651483207177113611779913473778621612022111272997012046566656529630099328400716167381648999467075058296014994386261153184349382512811284791283093718443305761130124354451553567698940332880063534964896232718591351915788384523154431565473550136758636737820913008182177361007254207024428925790210328538003741002017144530406303038573329054110740027879881255228828373534699688854889994726596881069274865283515053266995848742766004324120843736485005181099394769590646127615529729338841360197989438455947192257989816497894036874066465000637682251760640)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [376077273343189,696982703330719706422904815858779738318096,11330118057153216131603444010973007032995980672,305895130336728659599992193,4053716884894983555,2476107384224149959793493747097,92816327124199146550224188116196223913996724905438,92816327124199146550531197245938998222171707713019,233964330687434276836663131419840521727]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 50783023409248798203013080813838977674946634517008900288625478298962486057219874606686783869121354311263180058813468781794598607447657703868390786906400405244540268017377760610964061130526556576522320675499550248096164158203582571299594723648750435962829630532366981702473011778689259544116445292142162970114336642258369844397971826909868321685199248941937641932083016798330516876731962019872419757298945363633734905303644650145151536785896395139481524480827477057536602061816971042448453092408918537617457110161905424025291302633663837090710129982541628247700786299454870691562120480083635454876862389191887880578371957900810120410634173540040719534777411966012850865914170651558369411581902178702954010570088941074919737184642084909991874702591227764390125165056282242853932099201049686847888862611216811765057881948430040099917790556295254252259850319591893852080009669751458680917727780670262617731848958004766977722638593307770312936446319034977551166015568487116023887672557473517545925106982068731114065238694147041834469031020892538872306801585801414475004673666608751401177048850033328290056836837448163550523123896464555841978921797260656289049135996322194465792579141465352833605107665801012589219756006037619792859761670709297605521839214455467072043213406496434067361088772540523860409973797326487938101048376076993339267000313796366711830331413662893076455595863000618723364958126667067345855129500586608035645267464532716772422975937699208899355004337737332699806343923806082994697602016898642530937673034218423679339420030359656147095398157965084460420781704923627069488960062607252819827247629142489934459662094552196556931129964791559066626684446206393670330417719665005452651593064679266513332573280052884738193245557459004408596170262310105970777189545338192016879977450472004802588210236348744200180349990646461233178602190331345207989692824079742745618831027354370199438096948058185602560153594173474452945564623438034679343346606040291957615286674059335205385680783205696484887506414454939670164475402375038515925438364135313040806777726565195948272287045102700291611288488152741536946963845321042235663581010900807835096353014310921301569391358348361277666247152184824434344569474362784708774333393435124043260528744260547868649375879915041794378076177157621244745907953659595569013462685487389974014614910689016600730489290573137578437098647025292080854290426683186120258703115942776470597336389144658957263253062809374626615012522752163702207368777905010892677404372719232922251249658711226332194921574106099239957961402026462027909344801099340235265557461994434675465821631808440835904603893273506335510830017256293130319577598825091992226876175370071814522459090542109628295073367013552317941203586903088663642720)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28884459075113224721657490201257476,404832491332600835489793676550120404056382356462520970574862034453,1383071051898585953564873500451530966738588,9168669325553289412126479876531876,6277865082452712311009648246244630455131629139576640251562,2060145022143449308805405746868,7552904366339548134841564418568367107330819410868487235276,7552904366339548134830928322823659366646291874700294268624,9898935108905744071087423971829460,170161874024156654785567615723463649084,112484329277,631635856185367139739608831080037912553280,642528218485460509437607453847659352500033,170161874024157863711621393336489617219,92450951714866420821010033750646790491894877431746,169492229374586842638398503943075702753,3451287889962417692642306519123716671430657476987188333815159384877049,170161386968988904897166423515202856954,332936932656567698589566163749868858538852405300688430538614728277880482801663]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 26287450226633601469250534373573856328565244519725422419384085207735874483339447857440479675381365538570237608333977237244693684251617134416609428525240774454393403692569582759631324591184852965830779709253714136275269029495717581923606051066003272176225715562559986986737230406790300621565291659945446845848558140972694630393541642124054537154461271898394539844781072164723381765950103547655131792924758948926882976872935466095929568081214026287470782743347165000643696715517079933751605074779420849483669618208026771032121388609885984900320620222838180321919431918865384098117149673754290820354988926667311972262872627990402555064219236402399864310192908026276040940494502312743820870411315726732950099036264694746783092492617668249578777325403997174136779351826318178006941762971215021611558646933672112031594447831232677942024057653174134597866194962976022442621628033520348798884143367556734559494303684734022633413538078842425126206401674438415533060336982836576619967727615289186568155753248714965689644439430584443121080734087912423156039800087957082194383754329019786808150931334137807466416872942829927568262394977993771956170736665947891010765735210345495171821140344930755448616461319301505116252336557626983846009716875630637200012415909138418384990456318536895073337743148351345602143992382087726576782122264252106319592752552366527114771710837658292870927995206565211053976724453052836217873449880662274338649628391190499006784654853811906224642309376921230585280414912758918203475288318153749137018696313162183900740046438202693150257371812350078982620887285543755686992162306593894930414079868277023617675970290685170680938840990890685148773096616319578289647655936440197451471756235832550885633487523351175547628328033766130810359448127345022632894823375811569917780463058773410326537111231667218138853704438475812666791787373044444180048624022216869629178449966364284150302857294281264759223713031368825298545896021883896123721258236791201179723409484816248883510634376589475534142616688806534653771267620675291978285304784472138324181902496458805694602089537169049191132475265186451572421399413208373892091176816376710607370628306482262086600663719038676001499321880830330928860090645584793179031391569081230824899344634522386185082693657272650616984618890697296186316106107222869759308481740304407716602273013054203743984259466838498837155383151735644367020720482080092646702391196547655576399470368227617823461695133780684729091319210279940243994608473008803017450657032599881958848800493132303206229056453767775392176809740926340541577793492440108326278986506657164141115437464071766716073642545781725944244066108190395467440083833492469675574258829842013257203863651932037350723452466834385152170412113492748896269754259682105183865922)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1372180688227333019866329724149430953879563,89892075002357715984132473025017069939567084611957,102284044673,1355847790628334278319759990412968346429835,3397358117976464793016090730017424232996386268031630277011938999708147,115170388468,2416744296976998232226536761845,302259497341767516307401208,4594162027876526586,112540800462660577978444955356676042251649413982719]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 771096242075640152681677800504061344560958713017426659989140347228715089760642560545279184884391894977600109759479982807733347689099066237427782331918179714720387224762466847728320384723637420895965199713706236178449746431790082607368589361733508485328712648797913286436031029438235701667026845243686146957919567500566206176388262025574940404480419608012796285807933157777039639043131636113815752936910004117810336011974037041715187482061989622543913049234601901264428335817835490828415524441313435890035936101549020908537532579553433315763226803219221767481307513121187479904554017986078878888349292852686953999377094333922337246432297578991559563427131415245291930419982596505665502036290895056185750066985411685981174293568812583612796128177522163911115242201344847070677812817327747176532127807044289020386244744456271228426262778556819950543630906086477491182316039649971836450543173000936310550901299170741068355928928487553877101530878953756040373965100381325168197229391129538368453450081424367108530991683276760096905112968341076126372642539048844341947554435520377654035397763313574145456944838149074613957403757367571490259774136892448753731148899636243656595067927573262172897382009274701312600250585017746493956779112060829362388962299106204548904664643159282945892082832300915375877925595069888285517222588832904073388443876803662632671392248244146819138353456150818209410411466810439591061423631233902983248684074619388073302010691526117460838977417257471730453975628783861693460864869129326697529427509561563559359293340711666382926585483883872368350137681580731242374065970373430549252238227487567976794828588841485243093151078304820069199786383914639741923803851826899563243814980289517164960054990476536778823911815597827369717385897932281010411521680476205067484454159423943736479299776669340223761681096235773563152456987278134764087949856551941192333485005334510280959995368068885959580917671806076224628745829321461326845566451009548014200943668463088596151638892199091970021117633775675655916497431482416707563729250198814083679194085416086117220352790628186419982073244303913780079036061411685095603766460559847455946355079537775188099499873290780883494451468277290437366187234408724992100638222705969824785367508382119710010209041134553647444470052837271853621771841659933333268143200714150830146119915681366688310884004002618754812090630503979862312406561443746368815112218623802676706450074327485600214876869110911406306661242711657847255087630331528277914028710165361517998542344477289988150091941125179404496873749946743552861320856809556207617837282347497026961933337934702205983982066461317572474901575888686388346137624886045713618751737040426990049307857619210823438210781851558601612422653240537445219205076830672519625)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [10973153686811244626968081341889498657144089171,75109738728690418756195016480969271892,106041289301,313125069476415562310036054,108808341820198209905568343,462825229948708322984861304081945560263276,588049140975613677539383123599038117718654,308310620360366529175759487,29856974723800044552443613613894273,183036322654162629921428337663922542689814982907339886213213696063453828331141716402481814,3410838091310040112910499405287565307785458860176589659039871422933684,50825448204726578487612298209779937668037342200660665899657917,736395878419314408012785223236023964041126498922834929,377274194531349574265065336190870783606645658793851193236724006499498658802687]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1723084462637994005000831113294633853266184010166056585548887232806768105872041730295066018846711718755117237509132521900283023026937007902279422598467814145303460210670462451727470912516081974135963511936406055284412047170665883982360645136676759284010594188297745722909630110248441263362830314661537076233624924356958111011335391156763525446976716575780109342030599232858951809676615763737054921031409948193927718668522617539513593350505265723861800691543025340758250003468303903472908382544808319595524005474254442778686368665388431514673708116987128754738562311095566525746470351897548904587133701481572591171354172457839672427133333406298668858540145774532399835868164009196595049982656978449263727184757456508686702557229349621424878830840659237329496277633120864975742140120051474910484203377250686276071562211308351725936807736283503228256238267541382532955344851579260126905054315301418523891273463462840276592238965004830808125989255679761630798861367358046911518853656647177396450584740981492451951320270539718128604600205551220612786147624800343290724826587173210422730105361881983817967185937177630622711515189751828055779887384414698722648938041017731943074140928958724384398652750334209543183885187571328492376022050982740301735571414057241425875035691348086064374146962347024404749043553742791530161254110605697497364713655068718893427598276273376020084075935628093775399764380168810437140392399736784427385998801818419719017229053337252675192752472234591374213136713840756700119786646571202456656239406169800952892644872851778470779822737841593140549227690575258407599068967444717584856008147129064541339380606774464228827646677731128401117360897803809874565668339449817961052924557905689044965842247396159261498739142478083523797075661264975370826041602562738917070829295278038308579032061114218837792817386461411539330623600141243496606811510172060426962646518129430543711227628365600519042033590548366653845104607436675764854654824140455259054299695638675409905354724582328757605801113232763991484595650128952652846245748379147241739677361792757476247177834124557220489243407988891350379368975328871654505577404143101432102607343045962962137863189311154686210205997798367906139557165128041791985347778675786316058578315333445579553413955197836272956796084560075542354181555852326817602443455882512350188250200646415374314177741439710148117057740600907500096659216674930607527870704887762674332653601950098630747979551954518540100915918392181273912070008642778166044427512816137146164216084134555887608470124827477525178745823764507187108959454530105970940167956496984980558920813237741516516413683086441811499691251681801935137285364796260291611962493519919857578592682994910847421756702422123581804066493918108848485)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [421299992220590972020633526316565730749002404379609437219689802815,170161711735163219114867349852393974850,170161874024153026237221331964535843908,459410703171527897864088787,459410703171552091414867158,459410703171527889273859288,10973153686811244607161040713323414258758102312,3050406367162404153156858981674,3050559900741495211062046666027,496991795516798685240501984228469426582166464501893817030705327463,1393966072005861603025018141508527773887853,275169100621086469422597313534310657466,111411244502,86177918423,4594197249559834072,92450951714866420820930758436188512256261759610337,1677077010678536533701398393001201999326694,26445345836248448650056191243501278301609848488432320436270255420693527039902224684969231425127827375672044545509642115952127]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 112088215318023518179629307011952331208764098167151112549920683596104125952720900982273811437802976733850154272845518136219077225941189268551028818501510775192793314710984622767150256435224050779686677793649983317235030277273892641632704736033443359296493977301387711825642558368581061652896282710904640545473642301065006339445919497152742709424158412354033151644595710220366636395137771989334995980044886922027164714974223709918842283561524358382705329578603281152290274217825273374148599656139922726110814582015978858125153171662633179461649120271472062247758549341306244269717251754053879372524614815035484392152001053249321613870865946096804678543135266670151462382092160131124488763509055363275959240844093025955065836510873861991496502701227997604415976903779874734748199428146420729901076344336520265720851267266574547272530386385487469902069092176706970199952023450799195828365858408422673500284331800365407026767168652528570310858798010381400813233129643450751072771007606933531993953267271279591907457314702864492751808389703370136653506533727962875560989516791715662680231963609309758096478671083941506227321540822061149813952492785196744396316120887548725142107395612074802326373607532116452756164803783281589088734952091838335848942258526476676877179409691328113230076445203631598437465704354130973050184962450436606729353855397004359565972520834011024678254912529304474809279442493541722131124336769185532174204426585901949496127237222494158835543432972956497931187516616663911995195204957006819185483379701192683192452176764951627454503147729426037156829278798100383043873827366645009474904654198326013920946838270972466455107783569089442080751612387385416845743028863020570924182613434702508095193134432637677327351064918397662366562615484980560316953409223204851505936661171662747365387458229676224231069705077329309332186276851938169474407592598083855227173496944396607003293026649106168220481418177988538739754022536181460596589681253518630015259895249095542591046901217155064281097344812446911882014046048120954153935527801429707281608020809507736517355640492293365990549267278380726160736549692948564231824485769862737888988514239201412232356369257682053174124620409694326384367366573564552003093782325137986844256854343595192641820607050039292948853509276302170226649099323560204342541541454093970570142467230683284318317832281948597430913806691457515963990311904755014167303801025685974178973143522502342022034643025389096284320279575888946620841850886903096601463578424958404301617147373198701282136392572426914112513543734963652667805099058017690298840756132189316010407300386435331244183710897567825988449296414730618343975294648401312588518329235508416327895795023001772141113262776363174718028620881260692813337682317476832070032252249885225226234930341808852799459356)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [85080734004733911041514707424098823765,1747773322424286366500022733507257425112836,107114835813,3369077396250111846,1333989964816491174562956738415255711297407,1339496299659575750450777207472078005383091,588075061083800667375652665046339448909748,1388506927758849805116654611576665316700100,72754704325,104501560033977133321086949323536565204344136806347,71786506460144258936858119873542565837,2327598105857879732183733514191,205907363099917549484460020450248243249764540179792233106460520186238517045038469107593192,921985396281683120599836160177301843795043697571049452,127330109570085946423457525468491351455283197819608119526729514610843388442201129072635893,231612341010571974898678659971662708142337903647339618513664285325304095748095]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 31101771145513067185395425856843726917894226786799572065177874909501910758449393879231952644558421497750528902738071576575563685755683093062457820232840210333237686337206189585844472449310638598919504555363487404307206164822955956602239122014354426629137449446113818431929733572397447313756397330772924488186657107381987630361465956769581325078350975008797998762502574596739399163979315940455177710838718534567845944966656358269620418367998835343645646367093907994481379252239038545246736803404796687296492081823726289689171346287887642734502408927489051901684823784101579460194545251571574070185326077100919619744681877559170938461492060055151927493489008056812912175613596926413781375817058497941015010035387219779968573425749486942680898054826224304839792333242372880795691148994635034474866224623470304635167831445990411576143617188077720902944131861808831630576871395941296744932384077214587181415573451614635184719579812892011699489698103732307901701849798748277692657188117391300647721881516308484598827571249877987621258162653384990074503260698106926533982248869256144669150903533034391435973369263496786151394120453421556244437228897955841690509164193643972140033115299462013875601302858178901529078168723242833882320376661004626775560072951629521338001285620121485133239366952371685217516120137340316608543149872258685608558387731885158005051288971867670145862335506315605175478000155236994583230214118844798420451183795640957878463552697609609853081048294749136739731364980065572075748842915905848845425365026879843106340259596695567266757420260505254524388335586344412444759078194006214947002774574612990238364751384017102807210280734417654348092325024286749540683310832176411368832002665789001286042258667448552598344691676380430176409614435107727604446168691273201103321558989602940687353504249137415113266727377044197544092987635272300912167586307680470160543090683569115240622509176464184928301262434640321314472531540430884922883419669123449493532677664852384372303807489568470844765500869949150040294962651220633102353516884978864300565982657576830268018530950827259003720934993063956876538203288819842746006801008503667363210911200883061490134642390201676727273109120827276369369945060114214102992002517620350468616537799960439600680546760451795369904773116135866000096556923699949372218257126917786156478075748322906547972630563062224954805607595918387460286152432885411727353776719005065827965911548435530482456703926831492489401289305474949687147579210262444112829685398950962966830849821205668438696072911603443716806892540759905394760531248239077507464427756533006650813050840987453766971781793091532011405632907399218979066326012690136193541334801031632116219751230425862361492893443264781814125116551783472051131368)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2535534551182010452659606696136,3134635095102959929,170161387176995476036068814435271848251,6032632858415851353529439703960257776398871533362951401794,24502270023535241852161637049774403,631635859755516942799583274856517872202056,113023103305,642528218566996242961017271830360450478413,169495474579937720351154127388924096879,766340952447840858277788340856658137171360380168843636,36749823688780548878709,2218658173032206768000415510902,1393966072005861603024280199687992602734971,12668217197626220155342313316212396410123202940,6106177684080208340139999202433050045897971718427529097612,696981374102783361978372308610254248522126,85080734054267234995057582657896984992,83085918475215906520611185223248294306,1043089252426756937183500423551695958908486029248211946005967028595637961017848208067631952340,70000534780968901258504082014329984461360275398002142898209570244420601245304907428882060706009493992,1014566271877485996086475770865570409153467293007084284547346062784096216584299993118730007039]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 59533727282825535728396894224677224503526032037772211593991479381636463204513950475126345269714573727991673757826876580475724357877831806494977458103478683907271189620580793370517477081115590572810464103861674769927964011548611306121817845623518990884603717851956297680810087086822730473775222826426470135459305279633096856253945978662777000052807390979679696677413457089052894115159317080057057910052314014827499743537214942996468781402843934231312190221489581188413824476976361957875110761809717784357706080869230780620900809622703159273005373911699043767188332651427194721227346781784226497975550173027097423974243103929725710806532826339960072613533082809400934878804424381120960541581624060181581439175352827321152199878893743544942352921176602117080105448996740603238060173183582515244122404759864946597791416977943709301821719779913285916280090378363326586039361494413167820214626390984435431555155462311033620877198391442424395962832026962926464886824028177043575098082637222722560702569918548540701125586947822158087861853072314724683212194733927550791364881935368551992700007103169769072640777152162284871483655952123146559315559183021435945515802355866007770394241298878269064904714867417279577413003136584833106966276280577481546584411566317218388360316908757483069389549602346350798777220365702544936919843878410385678696700503594930478021400595471923507764077910682282414528445479910438998824197794277958410367275340645405286425225053056956644828206905454774316264481443053850691026284299890535189767303026778271878297108434314152228261252856473584719797001261692204971847014255252438109899489270718824527720540611877939972398662376325959918223698236210772603149853466080591594733574390431759909686707515505025291690986951405222952473543921394368282044995844359517826347918863541813794751848938604454946680275883240593159856982721518220611287591981372980801075186924377689014353429509554203859618691463322218821904222056629517755016288883476229770472124519739756254888700159497914553488417032033944365073935634941559355532581697517055520789127224029532041049494364917669099426646326484526968946793876306748817131198272344407825468743410168018416214332126407207359926685969618336455394471494549871515176373340066452266667521356511038082889603856784869427129122272628884941905836875677071398200691175105755978560080157531675336521678134615933548805632048165113323569283224646534777129983273343200059960509982937181109822884043785408327865085432380655309739285930577064582874810362255369113554319267741341388568371299914559113897671443562715485583058223595328913295573967537504861856993012697139559364784506726186621972849830491629074661218404820490812069887098112813318541232881169951418067640914772330301878514568338487877962172573527866229524653949798447250183074599443481388201534798037972)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [85080734004733915321735863648983724648,3119739471842978618173023204074,763336099371789873331251655572545175770743908720587522,419654286526247168123338136558272753928127236543102193384952345378,89892075002357715983736253627396920259137274033003,102285620076,83085918475215906520611240202051531630,51428270755452619251834597234657993327570818493864345277641598,36749823594208856814464,89892075002357715984181943474644471252523475710884,2040925904809318182765111694929676114066903969513194007240857844929755258622547278801566440340696553300786764815861779692348213474282,3550908836751909661733307090915521107275532891722732712994476141663902806356353475990607278237490244805446947969851896831]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 747357476975272137750642916334362353123575562670423957692282464106475928827518879045283972982008621823723755161722763004819515867964936764641496562144193223338719047053817315965118517188033200508848091645998558767769689003893197823652476500199478753099836761017118542247774693174112031886133795183661303287135561169730323901615578941935977939315340581554248538156394528337556187828194680688229028153285090902048167437003763615445506507134753258426866564453616659630468437332959463035946876033500193917746751395936134691297691366721390826354718170694512755807719505243488069901466382972531674114446855213069005064134638829921917081550238072360481061604886011454423122308830403256425861950610253374058766823204635880805062459201772282754097272819430103902377098578551318408007160424901188887713454136147270274834090555381326224589942910604241580188614176482423835784834882316716479761808300881193314055587003478526584351050187732285730941360632617535823972781732128259600902770208137123261077089816133155647337687512723926671729342311783926722819571081579418293358584690779231280975369244618833097985986586637780238466157008410860300105512205978383893522955033865971806500817972049739795400965737083902452162876966663413293374923174216429401578880636948296518068655840926864108210609368293161436210226151905547557206397663076224245834006979711036626195329836669092464883833798581538553982016401755517534470300437756174655825907498549331203950588961379519848808246117284686363906628857175780527230004268811964833495487383750794480425268938509237168503495994712499075027128321144045143507418134409728260585703671850293636579702834976800831883628597026299919822967272801101151469061832504831677293227997039416330640164315470499090158769818039657494502835441768705889610162152455396672121455501512874329399666990932117566323654400193518949095195719016346848801212551284045423850259837560573117001765800084674407271601154492155461797694964078217592318586110562759587634221916908885058863982114921653809781953121427458707403723572019486857046356545626870263278836588527564541725620507628926122145694387477948850783927815661392208270250474168618321417776098885052730094256191180904089119786993759792666483929259755661542438069982959551838113489639052363529733054615989933088898673972950582843060829815998167036288418084254859777002069757423065274122602111867492153703621959369531784877162270892113963764105465403421238023268135929675740862249682733369130304676168588970922723035294032839764246369693565285084172916016533868552998484316535301850529027948721275516048559061960903037447133095479044672969815008685833295009678341843957118084195438184110414933191671815247721555606237244210227324736039771631192400876275359220027819190388733)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [10973153686811244626920929397875600617570219106,169496448115705820236269866280304424054,253238623681415598033809484899729978504,766337663132373100961030199343255300890440497959974033,588077058089870051169119714449497123009688,56497220452723183958112934563301733608,115168163049,86177985770,4558058486881989875,3109854085711353904159242663164,2535607095586705448665343505674,43119338835974822836695080267181897560535141266934,4053716884894987768,85080734004727866412452671871337379322,6277838140764905355065468147631001923043733992201635935742,3367337156862788469287586772479]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5487438401850085775238489393436231708765353378230780695008782747531505005241633638484940218727887890503646704181755437115419556986923170612756108060990295542624367218923186987489956313845323318111360357242220904785068289299336928941332646432159696886494517745649063239854674196984228273048953202959109705586148370777663289048183604814616572730056673063052034060664580353288231878242241681345161607654015328029914921715089651795918452264434444713710449802704406379719137488152470835898238716286139482176857042751456977776151554164641709986488214448923593292139066190204208473828231418082199658200552870505670381914023167136251031067226330669661898061887886634411447617636798106011585428260539969435024432352108971389463741248164622297298654982657306204354994343032077256794670166015649488579189715446485642668035700314304662740583389920832999981903154444459195465254665898989090441185747086404083224393436673677789074029547510281118185050443895569661423020406646584540301371543597916698122085794633985962385385901186722574133794969504263856247220288981022272787308429019791741333508435949877033458315742584696604195865738257182779416373142676397476508186963930174040546434962538860650170666064924135854659208738553929069364840698466591822064892533973103572589660126055571151709580624971723233328849064068357086988235231509181396569526371515020517183021599573680293272945375307184234946412565553060379362134797614209477334554535457980597410499167669734401303991900790026658711504002504148583217232366268525439917854292942814345613896294862491011290637493451864348692327875958817401979112248301512981066110660150017437518039620397833984674333065051845318654933670016871584592331755593770557119521570575615020020792989940626697257831189600359824773508095382671962730123915476921405572116467503914225905813276148299257541627035038804602668509119012971622115690194591303869195141816085722262684401994910077382101541105791882699114637825725449690829448102751841556406585560822226043690000222345092410606393913086702806047544154394418205902609712566055944357488569535908306944753070855775610877754776334786132814246156018676425237110978371658291543740099555140550325529728171664881116799755641532134604241659413857030459233166584211072142583264085018228379006875160250425773220632190370046650699007345155814305593097520986308692954751089246455493709433688783721991675793294705515515349735918341876790134402370789511211455237016713433366215208996744087812720464730628388452435324298322071943541113040818622673100973700793613943435349566537927682843134955381445226147911027711303494965530884145730670462421624051444620773569497148614961188509154929955087806552056204827585377727141569818862612860759677666383833331067638856535099106955065988388981013378984787854028)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93547077942864598009642943182611422774198866982550,696973397761173752458366480077895551170202,4558058452253816501,94768248594,696962762638974782829834699979535342909204,93547077942864598009197253335363871780814275917654,93547077942864598009197253335364069996372753299453,3654539247305378467744176027647]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 44144933370230424581625830779150871703150168714882356386081868118163511540526168373021591884828934715226623469862248427540732714683258878545044265390791385121115356367405399084109870558410049004669482301925322834233488289324965204353622247499636205153975709785061546753915635355821248436049918955020784033411918404700241088628491729622763240782424908511360969425624999084591490697851520987411796205427612757596873140923721002406342141785409975916363635591803598724401378355969231357351497465134224635854655221085614081299709212005709820285297365151856009722160376565403588237165819101773945410202402609491901495335468736602568113183300594421982400213805971261332890874450319203437260124406080249485128661677648787924304884354569514076400038779762938344321516014781885236815835803554429753713917570003615381298436655705632456130160534883355028155282657006136874858155336353990667933944707699809824543366082104273323627504663192160465333706810971550298868760271784221611646656058757061875854348078349633674605469725534327007879842243923864876260226247067783719748233691251113614873367738158001082992635711727517724997517701877215243025447865327725411751593276481901328753018453945575445053772582006277132544314611880478308847395896671082225053391768883406537458430731771376744807118687685055008990178531609681936138531604118654304529835642955985707056904342362899025032993225783952220095946831346908701310585389295172278212548138838386006378808609796114705614716305689311260760428132213869749938354012426183978572439140979145090732502251827247688076860261470355584683347206259834282803173184627673139748862378569020389835129009976951302106156305999773372985022022503634897184694815050656827560804375898265702657996180621546552423932717285296741409931132526020449598983234730773683301141058264754838485524998209382907777415845510585162957043715705187777334469822334375569053622030273740929347154915376126506339363344283908480344120684653408739781201888545576411416191876173298198092717007824151573107726679516629677532575832755044215616486122579765962304648116388797692061000329476844276356265239720769566505021278651857827031712470322408866218540688546963216834193992109847282724044250327232609581910744581621005245913754328138056630414115121720882869911203993496471837640142814710515994130920120223031792320413435629743307757360162242882085112164259412251950653898807509521064786189446743098645218733097444733043895780940469496930766314770938292741739680628189711786395255932785593183663871609876904353329691456130514893507382602901381607262502299193004214262933137392508331934409074342502177388390571711225866621275896217332061177768609534444956060984237958216799319231954483383565526359007263320231987252016291556696351136669123056)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [4594091680337704973,85080734004733911041550745017210812531,664302963572076130396118206641637491357845,2436495720376259463444412577969,163512731842520454642087627230586419535,567391755516280,4486124005934676402,24502844439808779122927841721170402,17688410493397351927580410473003493,15543226269498134839554361859747911960911204057092824886086659422662924343955346602490,2535602259293131225981238655483,297431321235707770099153404,14005918903577455218296457596034950816995391998,18287661981695334861471315504383436226143631871]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3223929667669130082092407285687668182232842182571917513909015245574116400820550847436787558398718094930145298095091053622906044228215022964161581382919576174225762375863729066464801626018348809456166149583301384889751257259835978041680601691118178530543551694057839971593793680663818306890428196341368693351043511840540351566432836744447648927919492196006229881201608952806285260373759492534111860683865453991339070916768881680434072509710242856330564069332493406879027233399863438302593635881740501631870415391712071977147255577757379736907177193182639993070189745643852480360646484147110264788166282482827722075816481502334448699828634682744080712738598286834688159991365935900019768360954777273537416414807393145556731023099784977824126872901884864490214072081783262836414111406421883563808203743804636183162690831674356556587064785637881224994068788956226967532174554896166356176440916864445972283155219877872084387615763096917805136618109962353039935765940107323933821310686183712088046240290493188753456861353852284533843239690960954446049324711711831469299498397394359132006961711316049109522232888293593896207276271181609925698356328922029977239019812794199672658232792261847678901023632273954994742637126722407823491866541023510233739283592678302724935212870144690598410404335414747207567874498360230571358045319441599852536729382187873124574360918166589443346535121504472396836798931697531521726103849456622198653563484035431505168498828268054910690624408125854077309586440231032157690408552468091000863261920638548311312406069289772252499007898042074747127729616708043949210951404295911399877132448785475574886376901774872420661528412992222466126769588558373337548849228764850201140155967238086052497562715566227518974455456627209806351826960083465469732470402001535122257332814725644477662678870351654873008555187427609856152199066789783796044104803210576996268770349190476381069193167611197675734199339133535848509909122395871290230385218683598254240786703359692289393727134193464423279460814458568382963323295363044875073348335943884387577978067259614827132656255615451108825927598548447313841783428518195427375329367776293409194584380656405319743547384791775505603624520420928139879083144546493473217335854660990967366748808276557715096704515962585638946229486908754471732012929999872629761515274822075780276954460501350598385031782371636155425084761991616013922371030408272601941414639880250610263441318501306511642944790449841016931500479055896883572493276500350344898758445231653677971518876836123361154951616782615059592713376497938725862495259553951900050798663553531902347943577422280445963271939314649529174073012940517293419608673667467753704272182325685589294141962463491083191910638345248824969450330668007380338867928886026326249489655425284974667916907893)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3060338910847023991884305283599,45499763200996845870020075172936680921458217188873544032784079317420128828,1867717380088295296028389630126855973950425668949600602054660123436522462478514779,1393964742534457063177648154149231727819361,358763586864756131925386039149465333805076803371551395449165462118,110338685543,226183592854726418824972234380585759165161072587464874234051064623993740769968,20771653708129331003238309365988017,3763624253295746788246847109814,24990394904452795637423225273498301,308312391536045576582019776,93547390327539896314125813884443561730573563869935,29518267666326742809374,170161387176995479577843656787973716819,358763586864756137040641807919248857593159057515273771857726028678,1852895992665918823014172494871188411356790432363575620498202382953537940990376894,1043088257841014758002372601319185975190643879002155605810054930402315609803274682761812556777,21315167606091374071161950177091242122877143553794852495211147769014041599]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 248520027649374253745845894676241942443093288010019953662757901494454470366710975823905934045944055462569818811539072271066238064297093384485757770953356667915322504797139913690859943501775534682408681336715201855785192578288737024622500869305253304329697072644021498294256185048308804173274669373066247077402706400197020879561420188669210383903731459144573246980718845284739343300142692978064143203386670514534382028199059420990572307005811748746888263608527000929048641228578336136097423395548119937778773606006922704109276707426577234581621183238127262287241880938814859124129600650619617913055059710248162178232193884004576809138929169910026895476278821841684990380719802438544364204087221414176024452954444570851340962925169550302878404492404537470747422588211384034089804260229441161685341605801850677247322800390742379823524263565289076687691392694162327815243873166120187538328849556130609352131949226512940815518216160195197445951979456276973409406476742618387332703840723477319462168533639602788621974786319654782573556012084597331977715065591046096329905469403529755665999217758045411159399554895233327108093356669637372018001403794022648387168818434404490418940704993607438333144122911146414109526713034948545669469486904256315953663223201080773199530215219136706036952645237769102230254900428056780138680225327792436700659066054607792806539819027434340860186591921090179247432862924438665407143607101280819358457712443619887196631985857176262072748865665030574682391296044971918081791017206338079631716944774114420702738367506749879071927417013988006306696055512255671513987427874542764194158239929821713987508367712702816591262022207099359023746568285561642120290050522827785109891445138288488059881390981731610050752165789349391977055288602834774452386457902143826645617661747558908311023199736997604858320318564706087038276392543185861829394202468865288743668867431408394627338714709709106456513532701561075688563068644690441606785355571007725155266162188708384271981702316323286918722482018533137715415206757197641952263239515777373195257540979729814834127791483823277393081964857648232390293392834817483563637236801439431740919759748577739822923850379906546108908931852016644874454072339524677779341660982387160245824971368063635809002411254111174218264623264667188304935104477112100969709721597388026320271939065074078953158169182546168977342880049924167506989082494330373675715440262040793437370847961124288178503713776994087466172895326378576674495666452547340735869066231061146506863634871582204439522516158564405354929036094436460118606385693216110240453428094314936813659590104371984247916321389110779927853284733512905861058363124554034885390616476245717772827557741892833349261441711422160057917089644602901311467646952698841440604036429796747335936447809232019595547801881939996)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [5345994038354607655153546540100384467027756731578698873909,3356914906966624190909447957176735257878157517579384386921849598950735,170161387176995476036068814435271753040,20771713137713992172277761085979987,168167139247862280877583028173266435415,231611678321550261432513921170783795535648026635930327693777623922528446496122,2525695111463248951900774841725,170161874024153027712726600303609036159,1393966071437904609267349888834054372474246,231612340956642203314018894733299937087255273469413718943390374407306485349845,1355847789816819961110731062044533638741485,2466272763087386281561193102841,4486062442680106491,28272963879486593300103427822076554801429068722316094827222558580648427007]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2533205663089772639953989916617520762782123404473908792135161608840606551847176689453446504659801993817671309534804651702733356634429900827270821994363107073957826525052472129334871185078154021037294440965691372135745266388600850885203671140773139177600488239315392926439422006826369924864406842364068047454237921608492939522740951193214414172799647948495584604681997883757505163767971746612648041998631398721886863077017505061503364836247673908058716489485947233447819379585856141622357450622178955120004212292746179887922485454086006986882074652478127434985071665429707271793625769572680819893718353148184787223956548910845455301731542972057267061994666706365309918496500384338311204604121889017341837595122601401025528266821276492260608625699300622755134052585477761446799682046829890844221427927656156600839708376101349006207526371257166429243847587144959833032426843120253039113816796675257041917197467155556752172710282422092102090260587184388697786666076225215409948843240515507215134705607795369107821206821595142953900092452393626222850924648803729643718370355890104189517405833603423598083865798412893961884017189314873921421856464854722620123140002291735398020225020123541932086159130117871558721676619119232942289035029939285380242105207266831340940581968934995483664891820153349242153501578220788668407564026232477435723959596253678109145180386711912563033235483484724926700049211554371226746454525151442187720641680611363869585598257091876132702072635280596626337002328853997552755280041796071816211143794036232220606712883638896313733745143129825923285117551545765010698289558614636506444133410564006425128841807068223636183920057401650544463932362224715845540147291663850977988476130533412470474870877573096601797423547844212151998230187122839688410012588425407874563616127362007667338065697873047823309203860695301356932965215415104268263923926926306686009509674605223117258619060421750081694205898140905688269590602309972028080187343181201310602190952389455077770085543594179142438428788902028545344624232762810408735431912090079189576692163637716641808386507239401081581429233114140749954307248356361024831388996911765785839517623203026694119216966473139717056198689637900185592896986811125530652995988195188277692154046080351432386238053094598449188946422634428203999792253290534057592833787216747394462191792986460919388442476601603821207848568069606380914418989360951652982741116086432023474779435769186558827586826146622922094117968779631623338101787812828349151717492657826762712105996585729217862947436538210671144970534169684978209248881983368763870179548262851136196279833132834802391339406802552186958674849785301319904511082236088603306537448879373441156319640705695162890232907081808102797455763772076374896971346653067454389367700900535585072274401172)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [20771713137713992640713696326041182,1252323525821113308850080198654436314693220,50021979230487934645060217105635649842017420185821235897417404,78432646458880715076033638846721900275,79661518906840686168236683294884647234388752777074,20284846099372637051291845802934131,3545741969645007531852361318260,11151586871651753503233614087441631558274465653,79661518906871927732280651190027785402985743826883,34831632655246777532357,25962752021863695222973909487763399,3981522957050462152,3440877671008911307,302259202013680962824388556,25962752060549764298605005357629389,102820986830,696982703006131824495057818981187177660370,25151356648453666720943343101755351,25962752060549764298616001279213529,57850286539813209784282,3179184781838709303914417504219,3477194576313597916,4558164037853528037,25962752060549764298607202233401319,3188933404174860264,272502124987514570634266953187492839404,30830530399284500837729454212956141,302259202175821545871065070,2476113429001218344082526879727,3763571070004524796694849011696,4129915469156687636049093804018,3070240012718399102587789066227,2080011867345974157466462842796447872040950,302259202175757743859646457,302259201437125628630384634,543190959210491,19473272449302161369357371182891005,2812770241374834219821772390398,4070501601268664959395666345983]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 735315864929736662848054066581939146673177449425731038107189219515519508379752550641172234756233555526451714455870403283630194804465705899739411733338669045302479609461199552546834153269249794326357424768269357367326273561072367672731977127898201722996007886834843019590200904749583539604695870331603103881049307714814213200879612840697666378347556485145124550206445862798274631243998326360204436122974993285312460334195497151574373592122550893862895407176793281239694012946525914688611061688804133848682274542817782077074125605413355857888582674973800356685723307725188226636207477507614173029083516732759166177736654899595171960462895407382381479706018891635450999866852696282362579203261813620269238318905384257745443866064598378977865076071462052310976725326316399019582775019003153979882930794088291992821882244350261160284014981155663922972529774405767369243408954125635298072541142201897814572256524895039277159546377494753043311957864011995845764370361298349343717339939071566891448435760873030396041572845229151498853699275730083713213014142642545733043666660507248206732696041948309665430528000905965714621486881227687818176904376039745213043328752545188513611573568047769285227907715683566108353763255184257296638365601871610118613820271147154062713862884821479220808288620788035166730442434353351040823748970702677480171940553457912287190285155236053232557614458631896921545812903992898378293770136582094820226838244165217002425033774976550638553940222357568028652589395159479935143611295814261267620439498603493743342189305075849154220486276995841147528844813958037885702654171594480821865308976969893078047916779757952803743031652311563356689060005220487495064164072759720924583550827765683106068848899535998470048444484846008544604917439575692015184842469847190157154844587049032654926766658011512854629855897510817314483565270753585747333728710935750356183969210765006185427138944197488145636540553076178576012563681357156645643853579260979669425551320937734326218667875042357984288632809374744970431174360036078073238449228217785963445434655282267070889236808438013314188669108399725863276922088182456726294340643839807398907397830046449833142678153070394610970920340432124579659355852414954883369648387222244200895516340631560390760975157881117758991203137196592365609286192024120659741198314894491439271705657254138274494730226692291630502566184393028398932569281209737938934052912169278204996837806266757303962601733333448888199034276523239298693825305468142868459882487337447667447440670196379714413430049678155818236332043099761536858253922154219341078828285700753527105899799637339795921592346621515596108899136337876380281562581037848806266577842651252907765494271360017114541032799051984876441696251649420038779946950600316530356915861873544193960979849504457230956158449420817390175662803692212958163050464450068333516606382140209495060773729717038638433173043301042896957176403508361586160574292)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [114741705656808581752764157055650083207239662288897,3783299521305176830842949812226,25962752021863695313052503131996163,3070273862641348312204681232388,25475964287855740921818967542939655,30019224103154753232419264168443913,302259201436973890924396555,3109852876785534289526578069517,2535592585819890379564473892879,113023041552,113022517269,3152887019799789590,696982703574187865551030903098822479790104,696982703574168051256699809261694903009305,2535592580064073812629827600411,3763492480381408725488492265500,1065680231598922223085640093042479352474202607291744287,25151356648454109460826506562879520,305886716765732463999434788,302268204871364482190688295,25475964356764069755843485191028776,4630195248981491753,302267467199971058545213482,120899075936034176599932972,120899075990083970003451949,3793195778471064201276532015150,4594091676043067439,2535592586705838553247386484789,76533269004828565546979141405424748666883824349890957539819587,1143455870604581158355244672897784590480942855790477385,101554786866472840134737996,2416686261896018120991195086925,295012731618618168333975630,1170697633797293895739237700797320059142228,20852803089499247696010594343633073,11196286363370730962603412494759200873743565084,126291913823764885671706361947404288300,3369077396246774072,91718952049021344144841806378580673365723938996617,30992789678531565876379086517944715,302259497341694940752462221,3369068598006268302,2972734208815284624,2357318339682088434217295495570,93911204505017698035428944816738782573518215922129,45677100527549179792274289617232545303161377636829,2476109800747281267380511752671,1355845141178802269980320596499133914431972,27304478138911655051750,2387020432536822460557791511016,2476109800747281267381585756654,2525689059749898885415436730864,2089872509228112384576205013497,276871759909884336914481658,2387020432536786422964679524859,696982703330798934589404045295049543500284,1862084288150113327972156326399]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 790703604740824553396193922352403262897234446615694814506372756278584074517580440530057385109160471175772513278830535728848098125149057501207026763129988187898856470133369779113464678550876344194137782314922240278854225254442498274563168455138047850775606573922390335050208759493697907396541643902457367887954706310526751409082880008278303218842184133880858730875552200646188139200160881004979513116108420673522440924911607672795020958047370561550800757054121230756368692948578250347646295617662306566729400720794139973225483773852054185713236358823437934278075997383505259489875078759891229503909608183803242784619225390968781196957436671928445471910947167367212406267012632901849110074456260369487785180999518090579542988194985136378035302501662114003303321913150014649839994716784216592625940984561360443218320041628861068378231695686586040248715369821852194498579894598676717164856041131512588123793982285400668274547931987187299578004323634683003016449327404154460964422408133333020532879038396543928247229885148543456540925394867771624200320121780781362711336953275617004145814599167434570575209047685244111311518809405877346514812921427916500148328050474000913688387349947452161119506363451441370842724453650806133688581786202955056178301227800701384008233148232331006817746377813286593586198427753127007004725733924792781369555214645294413938934761093628334876588088038863905297690807107688634291089090992244423326169919859038655181927693593461341797805205228893969629854619368663542186230416443566976401619651826238380638901880699984119294095529697128799132230847097071086168737985346383870384396349532315564957219650696643644153732178518096544911355425604756178562937896264562832956173432142494063621970212879811176237435786079583927445012808669070927733863491429449073040050638776784591219167827883110681680104236704280992661200459598447141542788314930930346552677201797042581419845679855823582251793493877169657025243030044636535375595205647610600284368929299278750005956636711168507739784462285012669458649769267520849713584443395682800997448340677081894503241824273333467610321576271447889642218106661635888986913381977506778738091282391228864983465115341033065834030544788468793977977842988559695499595444592690928061847793363236326052399199057426417894870831820120543808394841782640408720191904720969938637871052281567942978676275846171123950591794735726875587417830688529754954883911131917313172802893188424895840113811888866303216020277917849593346213260603200012836189879073548555960359401107646557024332523066265010109001294375922823034869113731625357642200583096782037302742387269052561150945725824972898096758271801506514713992274429338718770421354057848216648661513525184147631851813194535345408247200740685656610504512271048445233986641440100499008958302315340443243820367693891195993957491264790340555128957720501550957310401258212150324265536700562351267881325551430813696866884084805632257230884308215514169732989410386396794)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [255110356602387759152153114,2535609513437948295167798362651,2535609513438236525543950074396,2535609511667060864091681407517,2535609513438236595912694252062,2535602258997767022645646934559,2357318339682664901566668685856,2357318339683169304724934181409,2357318339683169375093678359075,1822424259741797396353973600805,1822424258708167192497427956262,1383067065512821390445999223189796582801959,1393962083591420238795114293676311145300520,1393962083591420238795114293669714075533865,1393962083591657923281328362585868011782698,1822424259741797396354510602795,2525698738240834283651597124142,308304569161698425573032497,2357311081257230216420093805122,20203667001391243597500052203586115,1355845140690974540594698501302446861042246,79661518906867939885935007382152300186980098949867,1911606726310196729210108199686,1763032157536780691038927045578,91718952049021344144713037644904421139180110660601,2476113429001218337484919358458,87699822546361361120039197260878526904985576195067,3675253993133491196,17039163275814462356782182351146202302372594687]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 46505964916789971707741098902823621612148057099804097844371587222223199331346709001343496311022422576529501415964929446725847765632223634452893157348964630585686990713057505388599368025141658180458744418576736222465409220497987047613359880509568695939822694589181789804149815213116138135428652196103609762239795362178515405818036427447650113401077996406427622661470356197991453804531447880334515659484529894638592777561298314575471736757854415697472307076971804801386963888925796263875802261287529967439265211819643149030059232648121351347240222671183350545217193211681628144997984022719167302567993731599376342965033586281882953993759485223061000144926951857202715906879186008254958610581529934929767092229936902633452494291563263640582289574614427812400227875450691496088982404914619507803633118979666169202472575495121734391490515565830186494150826188678127837819432643475313201902671235754142435269180684661598805933906674401370283250245922985635249414570196123219511407820309400706960120814705260447798010223277345000390672197419879891029851305954021348060228631025483731255090270265079788441681724001495279771001587370552088031077016317420752118640230671776628089206252186126710933068348963976709731231257646616487502780879712541949570905889967815867809172875523565771148934196467404615450467657613836822329468768567695778206856664830053897120222681980694455411930336951538689436781012949790951726035885455696544679732418834065122448259327655184080405907500693020989798608156291478506357031247696606566124764487457100781298094005897123319514884802883650912143026136925323186265730986154886460752153038102073277569595858700886022923756352626586160494051826895330752960049825381773535784166561834333399729417267146031229933837071844975753938548907779569625022671266185041884132058597091868612411392135919787631598161669830011267707927255956607683409471713921822408128698589928369653238287042904730740431874927066591027473677953246677631130468852332981669186103825635317785530781560808960716297744635344838245156409839737713959316448258209533049194045264309452346264986800263511027356604735071197377182123467208752008212317640792425191045772078933467335373427993557467187510479345390853772714655140585089687238120323385714637733504199389207186909608414201026985883238624828797080558094264654846383375600164807075166493662579466755246770166202972055996957441899442262307959729739173819681836213255958170776951699569465373254451452814854253437750567281310079268132808865081467043657425143655813170703266116467668709658950020760995095412316964337482910351454200907442998870595984008755312005543625383431191873817858570518737325233870773800274013797829012006603550935695028269171332568635790862681627463596658268057270559623737005879197849490861013054558517699957174109578748360975188770627587489795552187826557396028008727966974425813462715201482331785725)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [170161873994436420369693773698247115829,273244834624853291473388599,2386975699329657326732950684772,309520579305700488205845609,11419293828651806142326854143336187789579142256,2386996253282308170458212516978,309520579431865049446630516,11419293828651806142326854143300150196467156085,229719520333741153487635581,144903458761958258934842708024035820676,276871759909884333155501190,20203666994137394018342037046903944,4125660111468643480,2357318338944218576706081604856,18824314508480208230939334521898234,2357318330089727378129968383227,257528946796050264481154301,166169159355416417539513310736393258282,160189661902575760036926418559965250921,3783299521305122776637540648300,1911609144309572045047866606957,139582015476439524382179868482713238517459620775279,17038956380811573655930221144156181564990866849,30830530399284500837764649861399988,79661518906863949930050336034780570661466977256904,79661518906859963300748280677048721285543203096046,3909597323738236399,92816461048461030789094609428433101084392502314483,15254214299192396537924257534887417,11374420079126532858756136051181295813152130559]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 6063783035182763561892640784646361203045154268040103856336772136507530348604719306545628882621930986493427662692093866013884644116756725500518674226720866404512084297734303652992561137913308611804423054935566522513241183355881780060742449670093838216418986819655531966086510460968956055534489116123013350539282382611251616399552298656008351679802381558505915809511008248480997213308456713105488533163552741696817768613086541386062253272445633019677950046908277124221675268067983507964140096676102117034788049191515008301106262730243236200620486751879149695910073932479255070652666592502362492446804078287479458779696204706824734282906065297644934605589016161257509674362208250472273184477475660084510365886328523791361260991945636637322945350720855891944860193349977778917623662141157736834606202126778387408348935232616697007300744309343675084700822527651187173396145953695764632564503078245824780624723471971571440414136396390632606483973730681425269489585536331294250639683988596253538025250086736538700134711900335014868605009329609133161215455801349059645621692113423081507602600866315012765129251286246386194077663587575583556650457041878885163459554375897318618068541614498792895460252282204787644827561549244662881097762847638707451630973331406360222113737176367399689116826012660790381633587768131211805976161653684114310373212448757365849704281511433633363147907160704586814023784371837643211647765057209932939732648354817904561215930501615269190863210155681658015146763212142245504674576284643898710739436893623556861412802290609435657796582781108733787104196143543480510007149265202117291367105138816412051352572966461519749320444469569099908213448434765420094383505152408217970137726355360047748761975565837441177116895137737987041146030990502537660592411376033015104830527991055749692369703194872419092432651343120457793336745580727988488226789535218016572917212187646178705632989617883468911195443346323327049586863460267245139973865590637173805049661340294811085538375270757469692920262243528301024169556700951492652845420496462092228310026618814753436950041169447077507428798470284839611502764387241780068543577357205417548355348140738620557099328041786860496562000796817107466124346544816868601368037714873995793597184621681167691084867364595533795840394901550606854726776318726402837358951975946126539018285429696320316714538291321992809090240355362237288346029433424657227248504883805997602724025369417635286864909895782190811994570458301051743882252039724881888263112427421133418449592370061167876113987836905192282171950330559927641393199650589345524244113444446157966936802632417593633697783281761400971671641508159246173399319021592502132626161114730998758343374599721171580570809392309231594579522213581636614057481321333428195367726479483602617246622870168841689945579828762350883674065682810086618760334872466891144184248)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1911606726310358863199840781905,11330134405329715672496900564994275034715637335,17688410493397352017667796183729769,1881891328335453094259516458603,1881891328335741324635668170349,1822462951123949722213193303663,538783247910513,538792912635507,3909388385120831094,3909388382436476536,538787543926394,3909566512446981756,3909460959330715262,14929616471421500385881686692742787,3981659298641626756,3909557724138587781,538793985328775,538792911586953,3332927624226424460,538787542877838,3333000207026243216,3333035391398332050,3404862071351428757,3404848875600496280,3332927621542069915,309519249140262825287632545,3332804476239759010,227305210901750399536613027,295005647095979992025810596,295005056800169633320158885,499222575662758,2972595670350186151,4269828106435839656,2972696825419941545,4269801718156773034,2972696838305105580,22433925260088940873390,2684330109825861297,2792559461285119666,22433925260088941659828,3441027209422128822,4629977526081439417,4017487967631132348,2535603464676202948021193492157,4629977527157016256,4305718348078335683,4305896475406321349,4305718350764525256,4017487970317321931,309513052259448694551627468,309513052259448690256660173,309513052187373504032687822,2535603467037386189456016099023,2476167835680669319275939055313,393664356239058,3441027207812302549,3441027207811516120,3441027209423046361,551988661929691,3440890868369671902,3440890868370196192,3440877673156921059,3441027207812040422,3080783218087511784,302259497161586142177216233,229723652836803212342019818,267204780931648221076178669,285334240503047353600984814,39192741615,499217473881841,2972696838304843507,3080783218087446261,3080783214866220792,4233759721898002170,3008725622975842044,367281180329725,3008725635861006080,3008725635860743938,2535588957566367572471097018115,2535603467037962650208319522564,309521022045522056463468293,3909460959331108615,3909388385120896778,3441027206738298636,3441027204590290703,3440890865148446482,3080589700819732244,3188689286016157463,3188867406899857177,3188794839132423964,3441027209422653215,3729294964137346849,3188794843964327716,4305718350762690341,287752387290181791840159526,287750321146750349220464423,287752387290181798282610472,229721881805248148834567977,4305861304722605866,4630226043360200491,4630226047117838124,4305958048055641901,4305958048057476911,4305958048057804593,4305896475404486451,4305896471648225077,4305896468962035511,4305958044299380537,4305896475406649147,4305896471646390077,288967806904016967266977600,4305953672291436353,4305953663701501762,194659489946288528196290374,194659490793035626886121289,309517775202445088764479306,309520136601859309996361547,309520136673969689182357324,30845982844473566054222,281709233787393999862155089,2357318334812147904195142043474,194659490792965258141943637,3405110588628551510,2900654627765569368,2900637035579524954,2900458905568954205,2900529283439937376,2900659048629028705,3981536154948093794,3981536153337481059,3981536151189997412,4017564950893381477,3441156982128527206,3405128185109563239,3188794843964262249,3188920188289828715,3188867411731695469,3188867424616597359,3188920201175385969,3188867424617252723,3441139385647515508,4630221632965199733,4305962459794524022,3188867424616662903,29517979400753062627193,4269924866682537850,32173914217391661762428,2792359320372529023,4017564951967123328,32173914217384145504130,230923574609438721526712199,230923574609438719379228556,4197796888599218062,4197796888599611280,3909566512447047570,3765464540254848915,3621327334833538964,3693384928871466902,228496573277049315358853019,228505427822304281140053920,19311171596151813776082063695726499,34535385730980857169829,3711282790689392550,267204780931709796950394793,285334240503034159461451690,285334240394947768404559787,285334240503047360043435948,309521907561374371651930029,309521022117658833593452462,309521907705524752689809327,309520136673969680592422832,309520136673916904034289585,309519841453954130643535794,287759176700890805498824627,34831632582670418069428,3675247370293921718,268405146561409287078234039,229720405633275511835412410,1881884073009647975408351266748,227304030166014491901708221,285332469507516692287604670,3441165780369033151,3404862069740029890,3404862071350642629,3404862067592546248,3404994014356588491,3404994012745975758,3404994008987879377,3404994014357374930,3404848875601020885,3404835679313479640,3404862069740554202,3404994012746762205,3404994011135363038,228505427714204695943628771,3404862071351166950,3404848873453012969,3404994014357571564,3404994012746500079,3332927624226490353,3333000207026636787,3333035391398725621,223676071791072987676592120,4197832090420267001,4630177654647834618,3675377153470023675,538793987557373,538792913160191]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1618387326294053842536518591524151778052167024333620678373208906585811365224852386197401952849287300056004251727585046728363176173382382035886819142883571630823664362225696551904740234546945981381201108956867176105677675782178489719428296328826602226999370214191470617655181574825429492281486341579935294992874097271242951419555219979549098608996576598745199917877858863545718315746632592539354795900928751396046923871133012344085990612539342207558260081438030134452097885716420943052003219953307623340525608062613483060617180526950640491280361156498899515703049954798475769273575686394397728682289768274322508406393047606800300804520639405831014521315778702963089199691245354533856040617771429335416080856194731184451119887295460529346202658884574172458555346493430579847954806995337193812372906193491753123920547577446189828102312921107429049662678504374272011695821920997240552593348348257853885266990253809730046429763740405863702191813385432841186363070514933212301066682259838587695182207903173625691296295768906697989044523279525024922881187259445018142579548548429684077591603048504664197234734089113880303858313884651512375190632902328689401051822864663657864447723191541361843296031659117955732267320061172741216131588633423449318773114784625085241037654993761451695274721039582664757205753246106606980245120152515999847353147958128630262945821416469127813342714261888715152030532113090262595771425472859960405368882175211561499009146037602089497895659602960856337064591425862429173075559158513955115590513473685479509779209280081587815762016145732606923750947725784298193707240063579589942042659035367653834887413955028362192164689744131418774612838632935471725698878293281639426948864384549615491511938787842643054182144676282502947805483111871229100719833989193048471667183514136728135026113988567701293711265889531146148189758129399733403092155126899452345130771053855399667654558009538843261422005235299820025244193299259011300366472179976434775515233799638281397117898706569876847222627520067025219308998601099878982207669700775475154425020467477970168655454967285068516427618117288839767128233436950702720741747223216551085775967516602034806852389476062177622142846379215987742394353548155633254161190782438644179089506949397457631489573902771321043695531239910128607314677017520286163156618492194218301979082851283095217663235510979633928519190838947457670838586132841647752626950304205598261053408237536373402568590854188923402712356115780662120112290699651144551691882073019820331324919376740420059720969672637204173288999050861014025922950918776678906604093880821295239588611497952266427995005869717964697484857063490149579304432216740773257215876428576804053244525831487075508972788621669098527943682887532635591602966531454445947615778147232518075040854261889119405562269001744737838043580758918034872503541512202380394306536155087903913364273248869966526127676023345174859120881745746441873468126310555305984529412511426158807087878103402105136796489616414379380641743404481095754919073651667730855183115816294642380531046893131548200412488171269551764606258792773345077153733847613766324277318920184886738738876323111365428931071102916083569605162258408149555284396914052605386471761055539971648698708833174134516885249501468840030575195667118771576247340747061157595264355110764594882746754212886932756425380093769597351974056137615198466155572114089254738444622568868819526981737148634229988678677379903108620993477208589199728503989556196007384459914710534190820526677089045512756366774797922438095283880767010866186858419628356522097575889719958895866155113)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [538793986902017,3981659315284625410,3909460959330781188,3981659301863245829,4017688096197527558,310712679784986916157442059,230923574609429923286206480,230914424916282972291713045,4629964329794422807,4269685155697149977,4197618765568100380,4197618765568034847,4629973125887445026,4629977527156754469,4629977523933956136,4629977526083012651,4197618762883680302,157531205911005928291100790044653996082,265991427100947728428845107,3440890867295930421,230923574609438721527236666,3440890867296454717,3441027209422915646,3440868874915891265,230923574501343532229314630,3440890868370458696,3440877673156397131,4630120480041355340,3441027206737774670,551988664092752,552017923557457,551988125059155,4522135245129926740,552017923622997,3332804477581903958,2900637026452654168,2900637035579459674,3981454775249946716,3981632903649839198,3693261768534935648,265991426992848141084936289,265991427100947726281361506,3981454772028721253,3981522959197948006,4269828108046452839,3333000207026309225,3333035391398398059,3008628865952598126,3044800599483172976,499217473947761,499205662722163,3729418124473878645,3981646104502093942,4522135253719861367,4630221644776753272,3981509762910931065,3981632903651674235,464016995141757,4017666099254085759,4017666099252250753,4017564948745898114,4017666088514832516,4630212839019923589,4629977527155181704,4629973121592477834,4629973128034928781,4630212847609858190,4629973125888493713,4629973128036501652,3765464525222463639,3765460127175952536,252695900209068110097991833,4269924875272472730,4197726519855040668,4197726519855106206,4197726519855433888,3044800624179497122,4305962474826909859,4630221647997585572,309512757039468324679862437,309513052259431098070616230,2720363305428273321,3909562122722035882,4269658764196858029,3404994014357113008,3404994011135887539,4269929247278516405,4269929250499741879,4269929250501970105,2612397857966016699,2612402256549464253,3729299388222097598,3729299388222621887,4269863279802075329,4269863273359624387,4269863276580849861,4269788517574789318,4269863279804303560,4269863276582684874,499223112534219,3333031001673386188,14929616471425485603300702764910798,1881821202668381521193013823699,20771663609231055453000540010465492,25476598186909184560250471853770966,15416453761723441452398792939358425,208704130068006052082776665404684093659,25476598186909184488190675033966812,19310735835213356224248912769665247,1274171390536447077072702421316935290964195,273242325795557675288381670,170160981241536027614386013092001630440,3909388382436477162,3909388385120831725,2535603467923370332534668413168,170160981251362167230327757007419689205,1822424258708167168303607793914,30993413601521029469472809687664892,282921554708838234358565118,79661518906840686168236683294884611201193418868993,32026574447600938797315,170160981241528771107268697585730930950,32026574447600938469639,32026574447600938469641,51428000973370932230559515342787334875651987011930066597103887,10223522998092606600189983728060691,11419277491109049636241431054062555279286552855,25476598182064921902456563477432601,2426509983659293608196579445018,14005907968678642374657981965327813658442385691,139581881650165002570032432048475563505210476939549,18287651050789317766623762421277597601055033630,3909388385120897312,700478014180270148527618100221567128647146894240500002,233961733657476848923948129604219095332,358763586864708230112025844141601654956464293854648270247209093413,3909388385120897319,170158871603539772352714629470800726315,302249756235717356492310829,1393958758411792701669401647683076793190706,1187045144790242392218819671803253551483190,667519686652966545288088527018457481931346057219950903,1393952112515479990902657098951912774650172,2208748607941143602650235783486,2535596205512214023151620409666,166168915966497542366478102707914361157,2476175084216883655499779557705,1881891323612546104659205376333,20771604155460055228972230916131151,29517817290944800508241,170160980538301449275531061883302725974,93547256490393620671584657754330982757882473433433,227305210901609636278192476,2416686261895964007394438433118,222460947289092205962807654,2535523666421118062492677785962,2357318330089421133355307190635,126291589107099709954279374871271786861,2476109793072967272594989336949,176512763069633664702695802,18376625373795758843743072913312354685219162509,2535603467923658741049421613456,1143452580530741067624308122885678889754794592646678930,139584602341079223306025986427014902089707612227995,3763566225299019015635474991516,93546765726979322015666302571188975342102563408292,11463770081178918058736147137944584121621301670,2535588959633159713592530454951,176521913789640917988919721,20771663459305509460494154408380849,1881896164923742905151954241973,2337493158377105640755647695289,227300783106628371508709820,2357238538033379124082815748544,1763032157536474446264265853377,2476107378171798227236154657221,170161468167939869935723003327210539463,1862067360679286979201206208970,309515561250812290309245388,11419277493765071600002292843221486669621250511,2030448968458081464560428927442,309520136673901510871501267,227305210649509225100364245,227305210325113699602155992,139581792447172245314398615415157402949422311950813,1862084285049006488624959998433,1274167394820169940416651761922753770539494,1301394643043727155786519339361888696781289,138852379852942959930288432717179143208505700993515,24989562852800868305889691612629487,2416732204175910064960669370865,14442521696851731928376219943717362,285330698169505725337717237,25962752079892577376419072032885242,1687967371834988670047828821479293296527869,25237776137969133472255]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 9288828212660968827900689918544443329744320548928983450800037768022653869015819642413719024752752792865822754570100094912311404235184282096732798527466128913695450141291069361763133196087189227713632687606181416012569858089122282718864797205189672826761657073580181169588600900278355239936051463300486325000595535068665085117653491067071189545719373004281946010397839409520193750328277690217583321654988313882962839015364022633475262026634107960717893289439863002775770331745183766219697993249931069564481604022973683607071258775614464952890728967550106977004066027704352415373786708589325130133458879375500408780703120278504334107513386854375556378451240467395208407220200984448444084901010960221086063128752462648045656985893370094233298522392323818801581498017022190961100053542291015204461269623383966538439781204888990139823755433787138286357066355594280913539803404199607937366258303055693574062647288643048112186478335099056153961509825049139720306004971378534289557838841236981077605162238132138346250980724444802534220058012177364616803892950879534063240783928306026556591122057477159562498799254688717618611126044021852574475192585232071259681211237299723516969586708133013993902700207450970941443980972761569335479928225765841608190314228675383404709867162724316594255618928980100658356155226861858228311283778235514212786340589607475923228086869682663935564686571913102768809096355219294469463990736381660563030326617327019027023748680978137098366328863656746054071846157117092750435792539007101781663129536260946624573825927162755487744664691309820166084175992721011832594621536139811886374690094624687923267185306337997278848827201167436992257004710404180941197588161813696909474371209244320785074310426376909432862674752653856626483728374543647785995924593154141537046361781363565044825511148966836133416038440590994936450660309606598716565076389157600438181458133575865358753518232860766926053529457317763983835888026042377672311501079582223393811480015421046999680147305483709309498202657856442537443970858618752623322174669960945036982939522241888364639059038343267949497199570652618113019845149724649440833425356278232804810418295197151028224283082295502390334262860773119381181879970802597129124577279981589771155744287477034420038701856625491012016906168986452226461515856842761331703534867097202498572175843428368300527897669598188788210557958770567263190151126253877819883129890154119205365903031822316682977486717387097366933047749287759701763054633259164411910571011200007173099952218103846496888097856660919826640767318404873739691026400092720352683916055588277088288919613695822224015590235857213412499218467384782555986011372124844350016903835411726931815943858719373905053051108543117409753795681744902716518919027049811792982651226984054815404263683975557625472027609755861072293601381658991926087605104143291175654888377953266347820903683881964099157696201880328018258884912273095874169129836094667586222103006472900388444664191256081693928320738052052356504273248414520022249643071638262973763604255281984252118083057817886568686543608621977736385937249184106540804433222191474206920597933472102955030709598387997080152101543504309132674402695721273452984277867604381774325332177526885301541121183982162708004511692896831813563297389806966256713064821323551705122332819099148538620057626085891947890019614037478870916040480388343565615101257346806382851305727513400484668945577410653339969586083463834337614261621914556052889361581772994033025782278493479829474438137978181563981822)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2416744297419719925040632449536,34978954355660457265668,37783183744840985627142,61151384419650298246720495578549930505,2347403937116246814981006707211,20770415615745909797177056091163149,11419342816018821564282026966309225680717171215,1881884066220093089630477077009,157532585124769760066593592329619851795,642521572183222312864880513917073539648020,25475320552990240451914939197475350,206049730578229280672846980363557882392,309512757039433114537478681,309512757039222004277889562,652587162884838901090194909551695030126098266256230939,85080896363045942512174709269613955616,2357311082585395789727181523489,252696047710892739140274722,20771663543932383481451765113244195,27747218057275863910950,343358694969481071651867178,1822441183670110169463532767787,144903458761948587528195644225394002477,1137492578816432560517221019945269500319719380283771440,34830839625847099542070,154865366161579200798224777933210765881,262367748839148635733117498,34536232504494134938172,2535486183817751905401205377598,34387469458659610217024,2535551466697598974481285466689,1393954772026156956846030048117371463682822,374782205260624452956703516,79661518906866607493447521041920414797127393233731,79661518906870595177434876998464477386001415064389,1393963412332638182333568772616617574746974,5345994038354518234378079963856933392240728120791992879978,1393940811075154689864049642794361702730606,281703477538549664532286320,86969071727695906334067524675770086997363460688785,11418983439950594127185631502573435430835800989,3451284587702480631577590729686237454386303138448117573159683211316130,20771604115560780220641285591747491,421292961057390945178840225998932080726217240125115877696969624501,3222072390311366160705146677114071333139830872676511732078350964739071]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 98066059662512516451396642812307726196699123348222785949636171276568489792188578136257627760711366368294865066178362071919092711803668329983341973409705683186031358105951587535925545573678392728603602081866684122095357463514446464054907830546421263729429945199766276381765663973156050050275786731464561463378110100984908114738142520722555773619025640965421501739208861192658426629860968873458539371757378770198943308711328236711323992676693849231149717302635121274800095020518934240736308884212038092098418183382061366749158452596414764369113924011094946752284534299436724887377938627008724623745173903796274807862699520453934162014192389184973791331339085895377038888728109468146421353726172642422474792069662655661099708160798923331570356351590428337260175279429906841401197342467821535219855265730881464879777085948010277764796915305960778707988703687411521593727496543831897572041173960060325898913956653355508438139757172938896447999754423578938954487577165127792719167868469209644075400727673872232263631268141622948460235174062933953424329881331072290338231001576879658478818701177134830447751267632340284912910338054264284530618417025908207017424035039290449722479879001562448283983416255833597634281845837443996146753081931358589244912367752338040546363937826095682877066869248936522515925461342664073307332000603459321373441991117179997154487869389759801738583492041731822513886342383970142837676057317064650677770617351854650344865392404188725383273980113271754093208297164229570296315322731495998658161340331266999111684026868720824946954704067172968121848682497850879077120214736491824876550159531368631675277982810620142985966514400816281240243696490412787067109623752209352795670960638762382414959627833402739815139158199872022360234178193348800746754998372308674801469636292019957085577812546899695739357045022776090573840210542614346071180868658268192400957295824603596171451804192874268989978717628376115317155660279141993261261992059239474451603067603731558128203480336386310201695684082918645412626756541785393017380392568016943410505529335240593263338378863307814992033765244294627111193374783044563168188540302347682930775596011304809745798117758702541235790155333026606024242304776754536882586906436853957810731905744748335685827571450300391172592815357592813705864658558922865810522937539098032572409033129054038940309871902474838949951250354508665229438478550585514740436464167240533230277101099611922698164005921790711000348559562832029711208354632358369094326192078246989541733611817343064088312681999195534810545723259929145806780559681286135522954894493667090055107504953293185204197918549457988413498076395482567443929442825582633602231084801474685819103716804413623693832071750820871942332688617461249315525168066885508800561418977585478796392447233038712916694098981502871232552400221368500280516398542557297922276838897523828446001542708257660351907971565080914089662175566018898176435682804904882620470)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [208709727993247201168622592194142784580,29046718226213709979128291342666829,222460061701235087790591058,20770633493192824024107635480349779,170160981241528767565061472277083409492,1822462951123409215482527206487,2535588943398007027988923370585,237951202477067261623241014717791849564,29665697277200490482782,87330343249949997210080694257227359475344891726976,87330343249949997291230159058227290224380807400588,285334240502994577042853006,37044989691937402342543,262363025607921848188030097,2535523668782013073550811745427,17688410493397352089736394465561749,302259497341677324943641750,170158790473901366305250082308524887191,766327431951851299112820045178086590731394771131452586,6277754322549565842332221810098887774141135912381154217168,170161549357012704612460995600067218644,2198831781030102558071107570901,3109852876785516261938761747670,2243316838444669283238600855519959997762779,3050406367014830200567182576871,5419556819664668087096729959647431963145292940053771603268,4278475537019274897607071059313,421296576692528425359363646835037239432195372872340332302833208735,9724306507185865172533935228825542168619634139,5689243074702615661532791049158996748175238441685891861989,48257979621484242947559,70000367845858206230755617764842920660865544448793575268916788579254435041984804269083468886162460140,8544966778058863065277785371684926838483925995235997518971735579058829280978320835339947741728243,4697645168451634561982464202593977012614484730902971616734384885577218380260544824771019197542720781327257087]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2408356186703882831384949389224829432344021009728092103903959550517872148251872683648837669542637476121592235809622583805380241228235592066352231171645111270438952490905879455279838157279766864904846004456843026056411018196141057593617585105574081922865574975369864618091051519445981492507001028863507906632288565790589883248961067295775319392442655210000385753480466754153985918190758872261085015440029218199168899006406467821494675275632337374351331565124843040032688312725392451895572963705340959611667063060690694798127294183979722241337374957426458254404528965295601371007822302132288695956872527953802949792756256946354489293913414767531786901303900370011951086377314264203961711979121040475176684593877517264997262077196086156682972366875816244765906251183791321876243982497111876947521098664122618296032693726161655095197475653306071635241963937640587204921737759314391859717840798203054601861733023038281869878189734979961048140541293221482568778862184157602012900856962759871905970950399343976781256889843366181229782932207236459650387885053834100649374068984727943311162148568394371370342027755992700977689498797928506456593094256132754993442668053450130655487363854031963601760074207213059416884833684109257618860556232538287228364065762380910047152832706651601393330670379628430401972385133228344884594363187805959588342664177203393563551634701402165534224568600077388739491901939288557758960026306324117180812134759406668739995008976051072311226377042213703348071138367265457281787287288737633746738822735768624140541375097929056461196527754816878938679324577222740930234293501492736781880423692293671699114000237287335279109306851083752964150045204125515619142283225118085276266802084175073040461241322806120970714205860249668171112605647761965385380490400577201963119747156920163452536554681622641262723037709752470235021301330305258279839740251402980856219419912742916134053679473736616843441930314482256414302941988999198538565329624685194472981660026108298346294527685587053099285262803759219987327438918663534923458866065647614090541118283911231299253057451076002043994274750186706917080290812401050213504851487339050280320811560008910398094481858563684671755361311356766465057269988115347922445501741037658417066357663114295319449403819176368026614613316240665846791939013066193409104422066688961919283831961857741254941870981543428129836971845631206594533580361953390094713265755462159736040543121597856066043055150303653800376912346655798024758202327448099542743994567396652320316011091797848895649202239712751022509846267739086976654244874230752737669175857585497701459566936732155772427539335281196494201741637516460949721932403198825833411035507321440385304521927399017260496667837859814529063703407950086709992563712276285726924347884554533000954334462771541132092909176985902777010139451533291122537064999453229428881711626505357884129572735458593181435411281905587970763206213)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [170161467920253930822864542003546115698,30846685441210545884804,1393951446197462656250381448513822449880709,309519250293267910496046761,20771168360670493974001020767719083,1187049134177575793304868380087155277877023,144903458761911107581160690928607842092,128623563427948760682007247195914598296437610499888,15879426531478895588794195454365201648579202870,20771544621898621934071397322051389,691532202392411744558381065598637794381632,295005647204066382545833793,2416686261895387447684209233731,231610463465918456338645206381572211221553470874641770736287937129495250489279,84415876716961412427884176111985217496,28272761653554499064776026169625557641212911519854718324658749338591088635,15543159557873115280789652304209740207360771517194360466121716245752423784112637005823]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 7885900343232271143464283029469780723647085443671248671359784534434694555883143423086391585226452711961672165602669129215007902531170846277077019200090736621721790012108471013675484485850881245117110625733081070159296560888935041333316855534574572587168088419107475472522497989795171224152304060517130235462644437504843821330155519190023154951008261659996970046685282360871332547641430719858206043595767830007860031513541889597913218450443419851135847355182504860435104086706859857160865785864602650571385328365283517357516999343358244798260409462091106641769695149491920862806174790299819628413797304810230082889717319346069463013307200335827396435981371696068275946185109217628589903274334497358965540532118826308053928627855724749097309224245896256033197218874439224780328970909883151446965546441535589987956135662357491011321666126301754695735297520055922146284916824870857846782289284743309437036728537644241128524455306426646804216180556541344661008158261413326954611435401284766876566114190210083853589257134877140946292194651455920786853738645657802584921271218391772641145540548975058852661659503056316887385862950568305950979930213950230185422289386419627531459242058412237544545302810572071826367479078819156184548613155679880307434537711072617065788036919261062977973098670352918847583217992135923169146973742117384797485297269132999901796108205724462552205871303143117035725358683865047071063463515253445825712038308938405980766539618008940515345475287059806399926444216557889746168157890682805393373844821315940450260892885961917650648524316394602323543333536599481551173556640104943866087199641524186555530204145969123243509288053678790852882492891496583674082489685830162335773291410334299309704139649846288668076281805681762852387562492672862921296398519949470136597660960939192000465934164852847391075025621025554934873681456116277429849342247452930639069228948514514673796303418898136672853068364266540015662001344005454555159920202059999436288196438080537412317734068164187105023831073889967021806542082857856582493515775946554432390054552649982502244477132477143879416656705741536745442658588720838362449060812650486648041083780228540985932190104477333220991613850990016419909683712341184881743373058118773680209421221409964833480963465961269299872360428968369204504004844147029714371689927203996843928446251892411779226430138380146576352865690032040152596048186560672255763459078397311760801830583466809872241468243891715483500933528478313996695727798755597083928697397427789706101866146772784181005964200152010393129915164256195091098246428722913338181676569904197635661102334834794739395275174394573300125076105811608625279622022857227507337138829923597767517859381152480497443592945908492400899521518486298041644306131912337470889493060185417892195475643950281273943971274136)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20771544757311301427809017472176144,20771544734342153108623269177282581,2812779912781391136855169585174,5345994038354518234379409516599066235199439335292696252444,9574297667064659878285155727265821,51428148110901787966061112949957245973311607317911612022575142,2357267555795653296298357346344,295005647204026774894039081,302266285743448088192241727,5345994038352600266844502172452142075811854164195009351748,14006555869632711227569907245027196160460476485,696965418741909699177306970215297899221064,3119763651097492908273139470409,125622431453288615953561247110061871186,1747775317402302949560148850773945526767709,50222797398272149425856944465235151554063703550253455794655329,295012731618618142562111586,25962752021863400093087530717991011,64282867764397963621950774042917687046923619743709610542321786,295012731618442220702158971,86969071727695908281545302265400663717942641250429,1290495638822960637099493547982103252455551,87334670149929128198167089408457970895013578952874,1187049134177575795723310459241955576959149,25962752021863695313032711385403566,5345994038352600272286358828312467853527219916220228620490,222463898407750463298359500,1676988607523698393455331857067281700606161,139581613736316991288566940601683959505286310285524,9724306507186108561451597490949815132997308630,16414742387655807838085023781487011831444689151,652587162885045804068289088179643258860604262229889362,79661518906868604418535816807200198603519510925653,238183181626622272690868572,5345994038354563042774113575164448925155232461466494718351,2476107382894056614918649958801,748368499832329162724705170167544106262399193898209718,43794383162184501430607988406506635865443291932751191639839176,1822401289708502933211546603979,12756848472799268104856097680498198143243407833,130084842025159910999088807111712467397372211024348,5345994038354295226927424210367650878016784913669720887796,674708296502670838812511758666788571714637795802207004679172215291,2347403937116246814985303052796,20771663466560245438227584306860542,1268649767868015439724938881980185106010623]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 7049009077342706620637404951871470382516311750391770439358723063851963561797087157709407477827202103778852653843326674218621708289658094881236393179305491421773810773012696641950720726704650837168940154989413510726115190435736429201632963353043624132035562735576640288979890922812576927451673351735164828884089399875294977834370076338337835266537588550810523727397451300572569850134189828264816927546683959303616619483216979427432325089537850870068715603724912844908756703954900452372235879681082223826060345862939865538290600924992750533383631165908324602364298387393660324376703616840261761789634106659554034528949402196505992045507941800754982931134907968963500950743086617702288006391586411751874087615194157537543979617357403877319430756222538331779112753635927784111984852323477948158321753899193148008618645078029310854946339183416271452018563439970349555674293276535547272280108575860184569891830092372784875582688802291686363503069964044045845726985377436923393902895275121927862606876882148224646666601302617513195915436697443679778944607183524658983490530572379105977010456096391474489695206112073047882521908979927340471723597579265563671666952170358387223026268190381213669163758059921617809343437445996778626133769762228915679327912106592149592777978131537934031066294669083172641766965334623798220254529028904359646684747256905098020851228010985512820923806443425495417285808854636023665128158447250697309929932339420799052624013928830804182556007696368247280746107481434248350770533785818824239434512555954629387032112076312761396599765871740718977096784691716614773192686048371703488848446130322010849958879718313011821439241383611067579565401411558032904085020440966929785634774718867060463432757266632154684472418783978656947812780104937171657493014506300692758873179038417213077977843389864431465391440021084138306982326318595875889769596637141746081255787077590168064641929820298464808221065030930079433900350982992393167708738056501472269061029153151280177995085381760297584731868775972468529524968583982490466454938477683487370696767423398479564709586558998855981538279636191741472581222270148899570517667485042302580409803785353182601995227916687818224757355222696966778712230940714571884142297761951593344650183264531434063839312334716801578772967594011750190257455079640728633590231406714949825694350720984103992710000929870398307942046008476190078194343977174407716805711853130920999603499534334032537130864608002703735688947992985648414998852000349142516958451159093561424242380735049990530177142645837889378270708467749696301264754558098751798340685522689976913030354003954080942426746608588242332478235190835549626893166956571858108691708411637467902493346090282157479145620981105707936472487711228051454217141423556776068301427474410504794406784057590212264526569662850004028941032129060602738011099710317253244327567948836883068690053918247264589265418793858308384378530707752660181325)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [20771663466560245438227582158852706,222460652141187026609984491,696982703330798934585419080196375429764078,696982703006072368314323423970137694262255,9724306507185784042895520621675412641786811377,1822462951123409215482527437810,222463898840140007991038963,170823485868855087020138860643698004980,28272923332589711359598937217295993164003090508161123546655375170175194111]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1676754161835126717002377747448184117924716446509987253042820713994592231456521025829134779251900072056802628198758027016191158164567562111874457987790815617807983092028384504788026418957926301106111930458652872738927060866617873267612016150737649983029168424851898245724780458734585876834253615745197596604476484950500070667700443324379448160599899990215901225595532538477543923861454806785480388191725660237814218278791403695406982897226301073975946292572104254301792448283656908188898569954386741066512501657158791383925356685467959160856683923688244930863406425763852682010280954621810078165236592801857540009723531074733490312567079056372693742305569051431761082083521551303172474431474136400581535543518931425842061119529972290001918244870466971091826892172773833612038087182542723138193712214500697301361840431283077756332285299969396587031957229624067093266262328741412288975764621312753211950717730642943186046584281436717315375462584200746971889346412304027724264794816422823507597563261616062175629576603006973159219907270134718650701253488059642372377606173001531809154585990840655696817310235872358024971416026887257647196859680241879735015395702085208529528637278084476491314798347616620729617961639977646748927156983055565616471028288738191812761033483798450843314391697527616048595759942775745696557031999680077337413100796850691460375227308343388549923562824211961320320783919362121280469800551462479461021181467592455005852777358596508214892128254392693576119075887365775108968075257242991432349220553354818038415075772338941247693487962903541397409526275948325379784240547556978194764156062414243200381513118186674260368107383493480484255190026827019851156599855423003939946569373276343427356984716824670746422327410856680347120843998724825749232853247621438555971254653029247651230682051779182798234373294801845930292809406265138284374349724723820430459052275286401794172362305343273951293842791237321684894696939377678346954959824819336240839076302758656186935844841050554271477432838666796378700220306649403941631323826076693935926164590298170817008215176693793773336670500235691689680150043277919258177985328612182138608178870946982366215976968605089459692816422153537254878559346958193438893795225296153967080960355619764353584440286123542737506901056843394937576757043130445318582954031769370089240297456392108839500963072643829328050920015176267239247433603782891796500268360181031647089013913685298801547878455301342287625443360205059879419933735349169371843534823708594024935244340132079095709226658206097166212918193883428030550728646491368625863801699973926367464759669271570859641896938943717476503729826769126057854620871628554060673563488156547980569305902770905600899437235395125254224339069478480262322052185238810305461180000446671992443488864198500367013)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [4327492738261676058658213106160162648425842019645096473583644375471226,20771663466560245438227585380603155,20284598508941172212989157650093334,691532202230152467729167702220253923628378,144903458761957050009005078996351112587,84415876716961412427884176114132702605,2476056600040639356252739032462,85080896363007256885965077529060890000,170158870969637100100016193425279767954,43794383162199848000626790034249999677546218259775415036892641,4327282090174148038552469531508553130717912136789240089735320919004671]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 2761660929512016234722018861378257034856893161039939368390136604106716809162754180524494217425914547113332295763349346360220652926794157718961613563541069278071374042905553531726188966845085382114215315836819821396129979690315835213349116776325999846883668125656950074437550892949224766236251555963161544217041307704742453773822239291168173633688622776381819507331407126533182682462277553342534549352042193559638301501682055755999068359395703317929055627248047488740573882243252208725605772439214285423383717562490420595717129501462707123270191807080294529660634566713805184798761945836573342713248169993132963798976916206244355559562123437667650609056249934480331379621221488295065573208967941118678423053171813253077756697479705603708802065537430587463661961940482818662417330587571710669889808929947064885679764917092990232414087240057732150500921300840875115341271592215603643605362515329187347601048844900297853380273628153742331690063222488572373120601361043974787226757716587392153879290716952486000613457159967444812035949858971931146548872988738502478976109951896822365615584153113316678533796265941751108408007269695558493382936057431606625525516334799447159430421404117874450644516017024029292586889358813146991213999119604118507776135317965598204837440452245477178099578397792695498070969110983011653367075875692468060369536299815634529940941876861254997663870495165035735385180015888138612519287247793711158514700457236821310927424951525559756808164237047495668058287869002864926829071587068432583827617147100264227358019827023916189802752231598622111922385436414788168367980855362387641342952598865566194742400459664109349213794382814629159130175118045136439697516999251524794705704743956741489165584359024501775712248210391120755352254505554764281940997843648234623881765985052728518585755923569276281945655691819518338082941199050208174611127550443677371010290184549611347863875987830997688493642927854556973439263652509693984363886582669208325570693977182531406104526895920079868203963711239805263406822360482392939371045197836678563385542167456352132670202142416347863452018303847039632948600934476486482116521390132702116377612827285545383320425042318095237885132802929364262718517589359084050111818412945146206347402070929519154387119700390190322257123516151682115564435936385210423743700609244326904559948162184118929442038167738903116078054726235778187534533492103499375336441971402433652945755863442624373650446136502071264911397447055347594400093746872701324891639916152474382306372356639373235053386964610258805008991957435928577662145816841536491446303288542140323804747487866302780227581363368040775274021661831804569663305035225793277998429864048609937653744231009731746410496168114409204221865161666312379461564313200262424524627003704847512094393895176)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2347403937116246814985301218901,1301323521556566432948277552972352617535070,144903458761911107581160633744875771585,79661518906840686006017061655276655687821295605484,10304464451482188981087557903177462,9724306507186108561452806416769423165101627242,229718043531108428878305144,103972638541730896039991172,1446059052037770437761556240268,79661518906840686006017061655276655687821295572943,79661518906840685762588508150059196171247967754197,166168510199423331008508871530253342684,79661518906840686006017061655276655685624957163509,2282719843435625864982467855798170576815319107155145248093074575396035335436556283,4314002881052747939444246629924542146275249283447899862338689228036095]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 73386221311454942859882736221859958405911572508661532096932529177586358765188055040552096224903911133383159547593704060248383399584869030320417706948359997175149516630297731975406931230893444839499821370975176234104713734183457531759258623964987607259974259035733888191093051547927522639790752178024601035956298473336740088156628700527881016658077208342973781445020646139188428808647452017651504843254183325068639918764150608122251263161025562900363149487061745409225999779474173143377240295331567839973555526432920062912002295177731666818155309427864674808092943456694976751895689837512821122890596069496293289653619287208909418184924977834920746011089727321711360811037656205552850858611991684865128332831019388573496982653797674203350708358185410658537037857193648722183061139463532601272190702814393746615578762400935831149926001203981421089432122397786877775646073880510367223387370236557437152441137390389321939510753525378373583372480712207150165032941882027658719441093806283960859766249270099074884873036977052526241782814875956458549611233083777503621112047078021058087967510389040875420360762531299992948741702998002197975818808949833610809705972229597763730407175776187522695077731406986395124340510300357965864716618043692162222761648752875691821476083162356115978477229103623338021931891982303472244166421170011668235337171683264406634165615412419739907758847733111606043673395957971873700394668356189039744902000586049829813779697240394952197488412399919683230023521876143085422298392731854911275159386769298429832585992860297365913108837054119935723680939781605096513843600454735898909608176049169670216465076665802565509981127870750971430234339003763467897029662007164934178394851983719662570423077509153433236091457921754942919328585467931279036771026744609653689146529895462046229329401214540956480985370945014479810544105017419887360751997162167357943059841419137295614324636339615851035797032314334669551258820303376052721630209791134568797786976085818862289869701653147951624023521996293660261317203209348288445031973199943482715264257907807976799274204035037637450540976772291821032329295128698965183718238583730956763898302431595601575379699104292560661393353369263315978209600569215666878572666310093058103401314172275392574323280608809332750146148655184944034439419356932443991792031624232398205415548845183769684711495428872993535695094643435116453956800645228057228796714001215717065159819513766862939192546876881710575990630210294974474792621129020035065201842853735547234003474137169241206167178460556788223063709774818462936201842240994960097795443052165741685928460874027556655086248712042415458316463864009339368839990399959493979765869314834850328200346529858268660974947033294618939269785997425561282171626249915757470721719870110123492864559021458649756256462501384781392052125)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [20771544757312630187857475374569600,17688410493397351999653397673728287,25962752060549764298607204380891424,25962752060549764298613802255964449,2337458098200531381621383125283,10304424834978504948729881152903462,2476109802223597300208262076711,2476107378171798227235617331497,287750321146486438779935019,254564767592143044953957139038564440364,144903458761911107581160633748097227058,2416686256287108793553277835581,38873682257861430137858536281631238515840153832045461615673821825581603160,1446067517174838908774751525227,11419168590781857040234042782335336176697399661,79661518906840686006017061658375906909966833670549,53350474805278961401275492651020497253402030299565,139949308749822101061003533833106374730795984705978,25962752079897299832980531294296508,1020149643147435606572920232382,2357318327137473667613817526719,2416744297418278671991918975425,200703233690689545283459534,1862067360679287040774394763738,11151701219823051246059223463489681192729336285,3464711910315721829050065470098355691268920121252475266558216443288063]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1384475068639006923786879277085829933107267982879223569861017180402632425183134124759153331793215596342221902624671735308570074253703222620180457701445776954957468701921437584288946687380324703035708869297927462199048571244868970663436391781988159914501824699348071906126835092835629734691100078680739020781309855732650842224669039437902342065705582364246981958066302184274413427710491191906468097677160066280303410822053829603050077214483274182711414883314430124234563599651654450704682665550356221832701982162077858586986501477605274777606356341617117849699386724379981566546285666571846100664660526812793451980819927092792336778318495297988828382333695158495277585746098508131388484208485679483773508521123535104432076587448580825654679715346830955591796924345270735752263092744292006016829415660547797475627224889116109350934423119454716198846179748608300755321303941618101355510620613736199764263059230719583149274471704367177486641527317071632133620241514700231958309297546087771365035101143423998006779503272958210339699265402546529231033048118842318118403514615489932881136947928113938652176707485781956797843917283734429106140350984493841341112845127770447545240542939514393155652872342201917949408503758580744433751435634914833709822756804768716459581109536152466438558971658144901511679966765878384204813415306169377122263764250922796432554122925987099801462481363262463296328100257918415823399723577631288896771184895231259224683354354908788729858233223180244780948043542388492577785353072956679710952283869021161838686403886602521789739275045210640529171108881215000795571808138153508944451201346303980734865581639774089948903939308845614861799366314628049651691706038881598234439611311009606501715149439637258578035840514927912787933496889974125482593733735074682764648242214066694064227023973892629053533486613681739712477885954863748505281245044213137988536572583778804495246237090350371768885868022280628487839654583918938570657215017701491386944955618463382403179688893328162984925319668878424304176744724148730019949211551465190771460661992845039494534489959893304554506886295693249967695061318448503988856581160576466326647634299015983746433958464104431417957182253890339270059397605749323986845174436888697177370123464962011526722396571213033397397551470865753903910373650629301945525185841345353833075829763342961122919502872695598570947119063549136149193744929644051938455565240857034243708764326923782986550330943253010789125795227397491968426200740198799462374836733707773868852090095734062421215952141375181641789501737169580516683811584623640653474762883544866505300112450615430214184525056463377364637861130521189370748871655952061708668775340459618198520303644969345960247282150366770145932981699586328243849105049119165849332647760633860411647398893570345465691493512646455696896244032410199240211962588)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [204718717670939428267012273768244369923,21547634661102282234407,139579918879681902798948907056258525339749163424320,49016220533533217602561040183266138052688667515427418254236510,1187049134177575796932236278929170237184888,652587162884838899761291769106624355226062930416950153,9724306507182700898753480293934450141855374226,2416686256287108771563045280659,9724306507182700928468879596591388633767631860,421298182796778353307651541141198618208560459554928643800451472383]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 797412429227955687120194960247596508357864746977445964041794789999292418039585941652018165537463580257453017042457926264510412122675257520430632770618992651880042669750550596535332099538619420873549013108478025982782929055836045494841016857762969873468725940940578008004133708737863460706615274248787911397343749347148019378756697568704333962085802381662553445472900249274913741760156364276342003805617705990385611721106412070351660554966302523683039715272225842743061550237574726987444417010870705541708120606800920280359070048542713962518774834268344947731835777329260800209197288211504407153230412883894803195792408813244102523048675652988895856910246815336834075152784700158091291545738374900217990079940073051791167340001019025197451978897947501894679371201471671313986988320056881038719179275839227471266559604119713589703618917042038200834674230075987489889605417917579216857434708202685088353077005775511724326506628849410116543071212378840307785127201678254273666159476808149922739488124858702428628208713759920235261802306439638957853344725265285343165132243701893338338065020209566369010000433030521747217265100902954822655988808299492528927403400697575764047031612798095926029808182338623482143872740466858809489464376747672558442536715634985423848765182887699678217524086235898953270647551602426118881046020880220265032700719820304406701497399247721805258772633103368643079353727001576788548809150041437015852944488455882933271989002892984804115178312571121745970976335705631225695430114963359245632219578919463586318458617135934834987432042268034916960648907535287821737779885958571747865411328829485276522904218328747264595438053656260205792256120938798413256690295526943205481139634512510224557771856151741197674269839853034074588356208028222780873096042306901120164111587610645738427868973963643215150108162633083040852143724336561832543971545135344621997719140919217976648696950347209446353289991334710406672061136507068284319095731204435252841413526753973483785501030115099363432133731649703924078372618638626380397856968054225342479232485327069923079667222272678357399840601451116389469860624111069653668120170995051673026437443598730451724484763549431059406634059193109769890213534566942306332508374274203416759910171837914393601215559670981639873698148880265997582629047093330724748934127245465994280689019599670941546798790562663600144484991349004833512832103477935113789839863730979675682740123099012271073825694368209458336159870672950114425991530968890309759572623254824101199667435170869639478622265497462162094216064399573536458642219172181289640209771730597617138782955394681049893010015293569597289248103366436212064101234755919950439627126529231255092940803567027213942971518251726937240069369308911377878880780610169456158589620)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [1143452580530741067624308122885679775396716892821085378,2337458098200963931694236064963,9024387428847189767852870914490957914391963943150045650144,1709659700647402259153704159668426920418533,1065649909454631710007892634395270154297950500889451751,2832579700150223467455416327463,470651267284899217671529608912271283528592601145766888516810169646,75109252228188723651690083224048459062,1187049134177575796932236278880784745356767,3486301506421700763513728818656,5345994038352600266844502172303575969666929782317269278178,28272923431334449472843567522585681041101720416515047103031665442376015359]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 6413738282185173895644253450008814617176464213474489314103081341982050063017936993230241569298911286287906947612288513918554518688664820110119495462705921956291555167857430031765462199391365222287023471315946966721675040061746270714909161298634559241904608945115387258089585860575008982434197554014852190094287717106654398077365027095759359476702596535498482280206889155746949090232894912488249499161801969768378809061569627869800632144617356274219934226701890541191294200251632636233365035695270505371450776717407259185853450193569720764924852524341444456991128222679638176973005856040674489524902888184852913400705962707083501194983251656422733806204339191766108722538944684009454915657743892688941785532770887138011539625237265691731545475418259012147089518747977211748359460370752121733089940909686844765420881192002439317445879113362258064937095247558051835481950192254891712699424415372721209133938172638810982208826309895397590561672400289479115302819186417958640507338050201923050667388153795919323523379940108424563949931021208834725461523828340511400378681856005299172737403814572532533638440461436035826415846669175554793644811724354131339852748244297828159167112618113835202448091296877610934610829814474726823984340900747274524454310957503449289063256865464424056139571288155471310580979607600899110265348539210154915239161674787478306737039585347309527792643204740709696959509111199802851434643173761551743245165169259137668372383863077928933061792351325075240073866692135354135401459984548069298104745471181128772948834217988504251634066802026111687799193681962456135605171688862146453627322620942567200530821775538073638038526808121968733601939249297187844038065053041020253391113914712329005933042281248692511186601994772956265628538045740093138825774764415578058670152203546272010873706001855703704012773790907722566970592034283313112304312694817086059303030839232067049668367555671393766480274975651439527483529599923953251518694445636418215950084321585394857104828566485714162094416077606091532912959578190064839107704659280431638947983307163596787149602896225252365342667700304689409777241920113546392106938800091177524507005311515528978341205348109035226303695505024489506501268062775991800652524556027327417925434874626317834815689387039998036810523494993648169797717417325209512786439854424186538024246687875498035622784770167342325078529776101969969954086357822764668717987682565734265447648631535366773421459913265243548049093444907396523157936462578505245110611850776773962084084610910402066764869855858114788796317235964399944745914046364332960979041946391410865106582475614468571689029070786269966843496163391546658698381606257495940429611919635208024927351537101201093566248959867523532278930685044295347422080293646086567077970707052)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1361274371142515815739210713264592876428829,2416686261895964007394438438536,2476107378171690132048467418762,2416686256286117986242898845489,93545829095684972873735954353658509577401272328154,17688410493397352053705398423347163,3109852876785516261933929291741,144903458761911107581160690928607453156,198285382015435887961595880,2476107382895281602813387759594,9724306507186108878388426064399427296824877037,144903458761957050009005078996351344626,1187049134177575793304868091856776441323508,35274102256442298294262,35274102256442300129272,1290498961974139164970297285521883989499899,157531611569108784786413242861558128638,25475914770254169506596976998670335]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 9353495896571620725669898174309258786999605515860694460742748919477704253736107419443573589430526382708567955562216647681570984854211824057881215551496630427594822978556222194447324545731096084195470779835256646121557220479332594943258493980246447825204392910016609631878508282308717786276822521782140196146527374972214710041757631968202194592040129543355711062543632784000014714941756072368290819964143483244037954063009447893718566092315627288930041673238744094517708907849145662780727089783977749455472454428590154102240028103139463398785781900435996740448376201384699564552238466390888237628810101044671074190643330974165618633716548437914524520832272757560964128992925327250917069708625517541221458328811501955097576917697259644549563893599511387631339305413705902248341151968585128893665081861831933219800244380826329332882199844663894444912245931185842876611637996882475960023950935125422122415928025434516071985664366508052262244938207957671364627550336275443105184079712330829670831720901741944088256457827637155188506521935083098064363113202193577255204770640128755830860952408873897034256055412324549046522081605093711457718572809431565493647804304417125277120851001600680758025151992961546366723775154021343569098093487089773439941084417793649923464462888856384786620898314438958279673680218351020221696954608491042906854163390380227580679812618876871863922042064599369392572511234149482556114996715955858575978366090374473000542366094329363077719804180055674010967675701401217924133335913685391583979916540071524933489959525859933607054866922783913576081944503006375803470426823179619391369544573973772747458544296734637690662311132477605890412369350004653293766355550205948716367071210709978617469674910890193151553968332415394498271491440232828167743128449789360348299797520373147287135337056148786420136047791909427766388939180197588610354700137638063977219327160729394098272454056311258841969036371993565008878088585395480143320805164215506309308408781461324485895387550839345798725331387568045679441919914272422197006180380885614574012268007240287902593060817933735625243761016015228110502280554177569810208730181632867747804118637291259195191120968324388551091536591375755793199252711432595224051551044316184205692479834259311321541919757350534407158376894096013397491987894204289448633260223808689493882479738134863393930946241164614183812810206023903669549092584683544044148199371188324711222037654122870639506104192451844834053446401221621017485906623114078060475602292735006599071051323491827569861315469070202367333850638366856430223316560923398276087763445683967051755999818424077368876863873475134663397339884204996210425370899099620190226366323399012779338103278744903510575760645239041990707889533251910558778658022963602915923455599509793565673281597079564946529971120710196)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3109849250450833332205639360513,144903458761964309762425101110238470151,144903458761911107581160633748097359922,1290495638822960564560697672015010469994765,393319986209234937033999731842297150377621121831910490409200968031,9724306507182700918565359282110126476976611683,1187049134177575793304868488197741496525226,1187049134177575793304868109871175488496123,197232367690134845132917495778183893915402054934792060683675223842861454189055]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 902100220946831991036072612604420470285350430534258751544249349801589881215869241459923931348190038085121844113545412290765188987375719766553794743368475881878785149589169031473126958180046188422316425805589316911597912198244037652284710854792445634620713299792502412752767370319333352316037686617599427113118807940946951187655182907319590273280160130736310978248590036010350884232402297696555321048716445904525856051535134638512723091807847582963039782545384657072143367094010269057447589402104749034938590729795681851066587284100989633175397229825120205815654200753563754492734699261194747548710425005226692836505774004718671346694507773474730001696285690859468347581205492785002347115772959757506489300432450512156768306288975328559941098122165867683924939383213552531330868714880488347640052683371279322930735746293464858518329093608633935022370076639729834125495380105519081091572018802869678110862123676695018173362866883353126631572039567579640768667553288810988531301595049071191104314807727148936357294829238976222018620056333234436898899289043025360444244991998130823991083913466103772281576034989837512136245517835275990022658442883959243665923024619160688492480013344459138861277799532056585885752313633938913126434151944350007982698008805199054823146931696136983398617374554546716180498355327974385327383612295979808479664192300537383757637477926495449254939200502437405566563639053098274646503007975641106849251019429205882289863129452831861212056939639490329672177505346122841046389446586055242536915481081958387191933290217659086962980244500734427579310946288343488992428144667167430777032425460434525790929538924282041981045147404970420324391264500639736725480415819901302109369262340942813089038426418045443580223072317177569963413014439361193467927863075554468775792198915776948636837794737463909971369117104141069916935382769326716680339553043835877883827125869239065850888183377994073986993508024345665788551161466150589018834035302017098176921020531245195681841305856257943774948708690450951354974072660834141866630249918889352315937252579470384049856958861823707920956929587430177166071974106489180103254819960101780773357937183440106987813433334761050241545343597824442587325490502435356415161334664063306595213628170306942509842818023252176465459037133482781292516035704130346025453074433273685367568114739427321584000422349439151101034518769532975107023096418556778914971058909598518476488028924792646389748208028015661103993114751351384457398498949833789813543640008658337349578901409913643775288301616887463385064193080453526429433553294223709785777274238112713713451230620363887734469865218109515001985738558516960521769427273038049542087065664712054421639314612873173112107220930162076218934684134658566657214721244063301689665493819084784120)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2535603467036233254750558839532,2159229796557293945270190171043,2159229796557293936464969524132,2159229796557293956265306448805,2357267556681169247565564568487,302253001853784446200669096,45943159977020366883151782859030241486396886825696526090528762719363851263]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 2593846784524485364470551048978608150650412060408445442416280077969657090470196722118111980517210388133059072381303919230426721212028055720976603319904737428675173777477192659906941644368350109526832133801004844138410755242491532304552652747397033130942439640943796619286631920732923585726763711324858203280504844478669035731797051964933272380906898329519177584268138244160817758911371158465802446896877967882996474413469439441184730461585003465152737868556314922844632031909770440063930485723796365744917437563622402031429511199845536546146708264092446345373660603314738204211548517635777661686137928604925475093283230943408565561897213246856219018430819911021085578949167346177746485835916417665426321870874258288810518016421257067157437399800669223650539628402794463408882084572515638312345023679705792706177636464573043546549195265330883567440355264722753046734426126316440329784824269816698857222685139428316311550863647757621875423792461014073514510014119901938479655469592302170841702566795042972518220944287305950466483024486202132342814289609860090518046489396255498252214477451085649015212723550205815291699281683419244919484719444429540109905253072153153183462407900777802818606032119028926555215063313776238433957607628250334552530329675014604355847533735894290420863742201667587045403134838419901600219003729018536665329412682239077792213168515990592888093120836587236452840350193241667584937460864176171077783619387719939613103283938161676432459865833661862969095018217542758279024610399572512521703950625442519223771788361516955392412178662875316109705481973237530075162879505722799665677903351385867038047165089871611408434600320234623403819354132973662454532852125026476010259616578538535836203299837066695072195170252229584265080060368738222008519118187492002389081863940183011212150885806422793471808645519224062507370780504300575836306294208663569603702142737513913496986000515785035034484352129528701375134055366441830181085066148936878972752405575384803119634769983265701194816563846764686549118481751382735121567378752490586226749494800715429527893084501142187091308167408979265702947967388799058349905993352548768830800382595857300028175447218272276028344482550489918453101975811170534471030398647046210122004590241146374306685445110246092548828435403467333499884043945890221742686230611962360445037002257697764216775872549579708084416492012276731958408612611499209113435091600112514249852181175301099323397136270965772156672497753218733827740706365772551556020660747108714976463231877521418684132091145476479795063758477064464674139811892049714338835470229723342479421673382455510520971198079234766322988392895272187341676752747790770217623255513089484915383228118993442684694191244235150227423356699642546903345702704475144329185)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1143465006461816131358677407103421324094918796726199317,5149738196295683167591849840316212064708191352941373484708865191666785,1137478695755308727748436013460157864725018663986324583,256940645352024482553033922328186342970794171804953428438315325746143164294278,652587162884838896437897033269809742883660552798659724,85142194681032277686293105549026773230690317264018,252571007609627413203777038046467122331,1399385996237660872869420268275143172613344,3109852876785516261934466262241,1399385996237660872868386836251654558246114,343792001737395872819846218335695847345504543856608596204752609258344474371326,1247988647227849143868280530180,176517928031873513542575379,652587162884838895108344518931235443199029340529419546,222463898407737269159355676,2938991303594929625465945369651487794720139662562104252144729707275557,1399385996237660872868386836251652142327257,222468621639003626236437979,29046718215332344422792315232544221,11463770081178917870537827766676860114962408945,25074378747928584291681817138905671099109927970004673027082721681302516213779570550271]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 2989018535597419361328564916223232310915158191201681060766312770397173036848271437569955018736106931244807880451095583911801116402224906284020978713167553411919792210377852014908842158486737063515576026103840005611960031358712325688731795554722450309787618754098591221493170144784045580154344593727779519839395247724424999513177085471028191451636650595441279701693443509071941459827065084630098970750486057657858063616508519487091658847337355075595170083743274509707904530481732538423650400225509419683217873369717868090254836626357960591139528969852957289069673838080637927075025493734508532603400425427557360518273051131413012429094471216884500053674520575019173845037747239804076246000221688840967647869472702325920190731781138319056898929558127829206501128816574468032857295775595923048202914824906080039074099752868476462008477194873108662574015931502015812176254727775254240782897945854275161948170403932556467520285912884878274063621004320501228597176344987974312127783795908870181015452084311421887853586534394131180462967747718505422700013620618880364317509785657250516659477826409811836780145814285305874377202588145446072297049618831959008752637686583847195364876158709904141409019223778963342789250088733209516451407629754780776538924345056258619675676182838814114970601370941760335077040949897631893393387024688631857837402584727654745435397598488593174388300111804956988615815645975551848335107066979019190885656817421928646717738092485408715815629253455875198532765822051243688360633294719568136051614147514923607620770827385569503562183997109998773805108290595666851454964786026727725834703510399579755408422657321129895693307329374124055152748605029813181150457118729525881647591174443672393632320856415558224964695007485178692063295090236601442740733694777524448501524326476181977232652824410384764215923689604383477491003141755161500645729282735661649174058812076574355233070160283607485294429857660885333993483253683334226665784060395028668870014386781278022456662600213812234605889799743125531876672015153547422933768612012314206436089635498639583152887881998252268044446798020644774397101828282216688114988581925949853095166101369246808247499693256963541451321243123929984117586622310811741860406894516623786893536862283426000193013420618680603044611464879543188570382090532493415356393904264588002344370407301639114874632542989556999652899624693817824600200354560499311623618228881765008496799670278220451786142524238228123264558496465069759810666874786670308466164871081912605579718121184224847787856833263184333741854459295679346225944287153411977939564676386571525895965008393736359346487712912093198932611295502395699485535772035754284967296098776114161469260010367432265549062486466228727544747820045218084814832318356830172917615284932687713492898409813218480896691676431230049660)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [170823485868855087020066752472124679754,51427363410326043112569713714188975244008204500201075196782162,17688410493397352053703199400093267,144903458761911106990450507622742943316,128621868391626639502783376871595373393054922729045,139583130671608411389380367986150358856485109196374,2069061694338067768964603625979701979997785,17688410493397351927589210593912410,144903458761911106990666697997041460827,144903458761911106990738773187293308508,112545350380986707402542866680125592638754754029149,144903458761911106990450507622741108318,17688410493397351981638999164708447,144903458761911106990450507622742681184,144903458761911106990378434635271956065,134467874940950251175598135547635090812740795131490,134467874940950251175598135547635090812740796180067,134467874940950251175598135547635090773156765918820,128621868391626639502783376871595373393054924301925,128621868391626639502783376871595373388655265605222,14273663976193776386371323841235462444756788840,14273663976193776386371323841235462442609305194,14273663976193776386371323841235449248469771884,128621868391626639502783376871300153425881874851437,14273663976193776386371323841235462444757313135,17688410493397351927589206566299248,17688410493397351927589206567347825,144903458761911106990738773188903921266,114737602836983061779868205805531969810738934277747,252571007609627413203650910870234162806,2069061694338067768964603625979697685030521,14006055033811408908672895221855580315754358395,5345994038352600228714930389795257737238025357749403018877,79661518906840685437951108622264890298044861408896,79661518906840685437951108621083812231382888801923,112545350380986707402542830412203430247289836201604,112545350380986707402542848546238298419317133731461,17038956380811573655930220406250418406892201607,1143465006461816106101803974542543739806369207972521608,2069061694338067768964603625913725106448011,114737602836983061779868205805531969810733296379532,1399385996237660895841814746065495484163725,2069061694338067768964603625973103031182991,9724306507186189691082752933804643065072117392,138852379852942963419041141865408594707785184601746,116929855292979416157153917551497144996617363383956,76736637607405139952355617333338622669873062386446903258343061,10928552196414182915143388969870101503674345110,93545829095684973036232915670414665981763136153239,144903458761961891320490052696285079192,5345994038352600228717588196482293767145992508960216114842,116929855292979416157153884907400800258861347301020,957889374560087377159891739768431688966693682700314270,116929855292979416157153884907400908327659680851616,79661518906840685437733191275632717003755485062818,5149708577012636929963599603259064294699986710582039881407627745191587,76738991798921916910303567639916321425153128247427480308115129,20771277222013252421848385881630518,170156599339756655262544736161463494457,5136291133053254271831436797627982633790380454954762103475675652384570,1393918873620442066611357401371770167977792,9724306507182700859129726892375601363572156361,79661518906840686005977419767101980595103980251089,9724306507182700928464042712721309398582880244,2426650235584561275413539284981,2816344072490386166786497729951313909715602356892492943219093052029702985518868476,4179213029985041696598746478915076316540407445255194634520640706308095]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 40157128536405180120207121224675299009268866607672711666374997724934108949764167281298562565958766504760240547752328553103160875654328624666544993194032591029678670655014489160728777680517126460144037520076127135152860745694509439046115181643098512376599724590286721459566130674417135778652989705776738701460899554933938105896795168984214610581009137104055734408130426529205187453788563705386302251785522395096061304932110648029883294786313298688830513398572843027531664551113233113647328921648851381303795491687290204722138069464654509444433090852434964290515306892691170186839214508879539946335330282932042024627403117164976894040549766333441999557435947984574735507745422953440690462117948741628761920092361575238001248263390913506378629201076374664736052317911101010444908394232640386068419424318786244124041860136661007883851497840514032472251039888823548796218981616137667046800751087227790189334676222738747079621585868212411290011007049918182985078659704923755452910214012422103561268714422037537402974235474773695514775019816150818004577190353902728002708664440674056576713636713631571966094827132013723203473336505335690307992276113328921333520762126372961023896183842984077481998997273403427813549335574469873176554117058983041531976450804047501996443577565198414727012860501612783308747635853411258603657182020083561481702560653040523188032012906965026804216378526607468907324781149591783711509616622742721834711655626699057706705442068976000336172975082289982973322218422210355639595619849465483462864120998916293712195362853896617094923185195757938766652964910189227539179175342168563923317970683368007373533879919344099936783548280046999990141854054397868310933874212321053891203792664694804584627940262824067808709452220171379717624744106946755702962630519223854439647081296804584161568916549603325111482057183203471533826713447503844937798099735214076024542311350886321316442810212520609897908932502367523329834848914629074341177823710010471714269591125360966944219030739490398497738188907328562495979212607595502692616339291677048859292069256396303887825914908372793690768613527154369503227387943329456426056202527696992211449408002432242480291168271937681637523486269078211753090870419537741669577832791357568155115460242857264573285538591045779807317688303112610897765385040205080470163199322947151394562382703892590429455797979794169953521249895181256677624228419512996519791042622931267368649151956617927733512803732750307238990942951493317621628270617772483704433235546742802713073367062634187829341170864912127865132003103678121835734025164550973656041536462026667094686159051263964534632835764647218960289659744312031762210164983144524282868723488019633368950112846003836653656814046358255133999400299253881813796596267018021227505493193104659337555466318113247984752194957822182294335809575563379010098257811316854479479923949587173848419284343242794744773234068771922006853425418059649517754925986082179801562706099508024318859527422249224882874484893989050986255499183798110332469)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [1187049134177575788467984239791941109082233,9724306507182700928464042712721309400998799505,1881891324203310364154538977426,1881891326564493605589361584275,1881869563538557300829394266260,295005056547932869278460054,17038956380811573655930220406250383222520113303,13738446091429041430974466602529752389208139928,13738446091429041430974466602475702592851306650,302259497341730125124561051,302259497017435767581796508,229723652692652837746600093,13738446091429041430974466602529752389207615647,17038956380811573655930220406106268034444257441,14006055033811408908672895221909632310328518819,14006055033811408908672895221909632312476002469,14006055033811408908672895221909632312476526758,17038956380811573655930220406160331021182003368,16949753400017451163355614461748357045433591979,2535453542820622358795221690544,222464194384397138925086897,130083370028957542420987075003971573851105359194290,124237363479633930748172316327931874452413992298675,130083370028957542420987075003528797923747690604724,114737602836983065430939626209244064009519132764342,114737602836983061779848357657883707910405364213943,114737602836983061779848357657883707910405901183160,372364058473490014717536445,10393334311649447959752576360965125093526235327,114737602836983061779848357657883707910401605691584,379620269830417386161760449,3070215826380479234160023038148,1916615193957487337332716185504738121279686,138852379852942959930229005549335676846315754416329,8337428329473320228364513900477797655468038568332745369802,1361277694293426917130786150703863811729613,9367265332935197748090285318991252876051532536042976143566,6277754322549565809639857631126552456772818235792617859279,10102863192550824209544165848162573184874438804229019592913,625343159145468622062268631376718150394321069601246956807001172180,144903458761948590922865002921894897878,17038956380811573655930220405872063253312432344,17038956380811574101611604139181640173732980955,114737602836983061779848357657883707903804535924956,875220383131869,892812569176286,58735730255351268272351,864225266854113,106042026210,1446059053513509985650163476708,34831632472702073858277,295005056223462562494048486,2050181047420753291036376000744,1822424258708455469053067880682,302259496584879069740296427,21547958946665342593261,285340733216375388828494062,939930442440565242100517745952728657181166222231726321,48012620066275687082077514833888812247840824425420083313273076,43794383162184501073747048615685168421454652137653866532464886,1187049134177575796931645568715062743329089,20771336727761126084748537824176469,128621868391626640719985472424603566958902715836758,1187049134177575788465770432296333846964582,1187049134177575788465770432285338730686888,1187049134177575788465770432276541832358372,1187049134177575788465770432291935800453619,1043086763928399462550095560304638708260880563271543764444104573749590121479140555349468047871]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 26040001226099688656407163554651879835774010524636842379430259003019556131905444449495628243081125981690594211078740769081231519287412009971511648386790021875003692780461264576328627440094783543213266222004223693378832646127139997621046168916511136386298810774566203321153795117945794335582766453060185878736331472175265428815866755971595916613581072457189228552681451794085137769092017110967996713082942942610564084588369196364135704346157918502899931725544024881879421947908526544043061816419466066386756351275115567340553193069408411074012430822170713334284323536918989361852309775162774223712261003320679588051488669188914511803335781896082708314985757841823624935279117687988539527669293829639212521290124002796608770354772051793121997541798589795155627218492439287421428784360864592778554154255038539158309975592248896939645280018045566816712704693211997960720091518465434912465479004221390086107253606113698539920726436288282076987223759735130078559085567156093897020003029509294006886752205093073118324487681060394484644247768099223087236401610424640789116510293076515879819495930930863518557156168163660215415751785340966852577301452679565515721168739649490203209353478401666042918972341926836201822748017543531871040871399822926821768003561433495539157818677598545896832124743809232280076736618223547617004024120492022115953994015503988749394303057195407337607028939049323256090159267429333751504189805452014424470532956825640380770880073774800504086991176722024811494919331836534507409875737774305880507249219441438314581474228765805631186977139214267407146917707620824206836900014861942905735050811544317614286146611076041983389786409070146090327355635603812588047010277945664592721942403319624881305089876596612372679142625378565495837554344175274500305539634409105314421364186163574552238709434559377364098964474091671231614118095008816415609466355844101733478139984009268621791798239339430230435252494165346214093413877250297054846505167465287372493970868566090954679325141212215123427416293224252392948894550098653819696244538856096534680862590370882804698496411320375756608747097125572416658000761418848227270991255067546096375880398980094653581309712432466722422395958925019174856537878537478404622476540713709518621466435211522569019645742005473958111187262600066123659114738003771143622805362294028420714583212644758807959087628549735309250829197816850370727772698615828116605664558564471448883415619874486237575828171984993601977160003230925392176281929266835320837305538381098964289822799456019621280145651225747712975848953567519894242847827815674925824583162020563955629271706700285627576005603233106161758015836623543532437944454559144281473645627429221980673784110413569996613237253127536531777273113483120799135036935258330620058507741260673150213560087332002810353665517200308646149302573468135268979453408817618758975647549295033261114863724684979995468823126138262408417226933898720874562924596115041498867099941134921525649612600331387399249591260858611519824980165134562134956464285807343889985717168861591043756748723173660312040)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2535596210383613783224716323389,17688410493397351927545226100403079,1140471851108562416925322808156988716071079111214197644,17688410493397351927545227981319081,2069061694338067768964603625970901592009647,17688410493397351927545227981319093,652587162885078497097000908918437571765812632268794845,652587162885078497097000908918437571765812633610972130,76535770351872766435521814454000967946499615312070477209365494,5149876418678498148915468223204620635320674362552031275482475532282879]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 39080173956737510699708540659833050339907357851745374484522568488959155545217527537036307101327193146133299624238377702273184947772282298402497129076657247590028213541136260758432730295722932945874071726936446312176055587430338006336667642836759284759145644619877211974832183966417670537791898337933786881514494571437297870630149882784503511469122208717723521621585400515468976259005772661972280612645968492797520390594422345378308258375951294820098192138053057291455986055280273890755107330710022545336625761043651466575042153242021989649582546697571930069265118254746743518954972470169197031862026682968627663345815079387396211687451616516264459788617178098148992142920260755099545060158538050381574640778004763146069353112934186985665375834710912596499229395097709627843066338893507204761921350521540086726644777130213814996801433642427710670933843646086331275442569378986747435228130734404438294642144022211427463842302711660839261288213799832136732808978938210647711973653981204797302461704843186905459231079377870767059542022674370482253511687428641805793039645574654286018005883750558447143444274027951662873512426472915776213966840048185891351611116377762954439312149951087255420489642987430819913768225724632025151221419440413144792578946405376331034232602874897240956310487353787922275050264967366504197081515909831657713766363744048864100322918247193300523619022209997102946407353642734652815434240508544017295589408985160796023251861922915418159264568293436851247692085751339738621314122422732894267462415619188636511142887217599203313705466628341516263241141683468657502742151700202456458513070907488066914292246761604977902294884930409412791676678651131112920953446369302103769750695219184432077515803741295622503615081740925547917704623050342018825312989614728564196363262920662671040655442258738650106348392318389159869989550085738224715124880995733716541974842095360601477531844109661187394117481338982806904333481948993443734398416618198478147948505536793350767979764765564575411489505490673736075401163329117134914132532551885552856635879374446335590010379658331468437228467285587332308014686792757508545944783878534710786679500568267444366045498630657924143654110311872413539997236679425501228962898219187320062483426026824418572083797385361735098987702764419625807075695715018460257907734956272077863191943177966660071722237346238915352633265646627268079993799432917130049818363515440011032513755797962120103524043193470541217293295999953092133107086540556999773503215255200101693953413121888794685244552319992904614611244214471324958182888348634026680861439821866907892123721748736535858661195123617535064178838905235818556129158216265270528467637256764665400967703192418564240241318843732242181019641675765818287312752548870918937914980774829206781429104178609329545930548894698473375909755358696)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2069061694338067768964603625937914632530958,2069061694338067768964603625946710724242706,16949753400017451539720819361671987678428982577,17688410493397352053696596156312997,526624538213813711407890293315517504970181749697362753737249451451,3209175079977354813832905103454873796595898225629672457400905707555797409013001727]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 13433253169294455565766633555483250562059935673167474731369627116050259842643736397059388268860843775090060768138014974695359135889499946923146419360655268849232781900384104407737427768874650529883075389395629520673223295952647432116009436211714199100609128703739594275238248860399772292433770540653309173035152627668750308740347657901563956364209837302615389416172029442243980956786500463796787874199578268070591886889343980026538915957936578897007043449803817890762879112403953341243355171958247322879961146194492584481034540140187967604501597459783064719186259572918613325270931162360471292931980191987522929359867569747989291078198221769221525024426514243993678008719819212330751170359521249326968936610993007461964263287248706285699290791207002484165454703622883545317861041346522887935608855517277780645638085491733245267374252132422322077218426462381522076143985617945088636655054430912362628434852903929061105451449810884863971285049387157906602030126424739714579343712526741250902461693596404915818584062776488149367314980375153731032090115998500825079101009995471588000388792885657728963244526220171736146323937922449714550474773898371591831138185998145635891618469496019606043051964858205824760996885449440209185010941069656314547410564391657439926231492354790176621071835387559192260785008228068536450630424549351620164845347951448077927663593697018715506385695582509070758498106777734480500674252503831077093251120299861955000643330741449237489707733145096713709380306904398894040817002421105183222817600799184309381967294507750772711470280001069918621261953937527003126988067999715703047485752244298655340441804621797338789766397511172081792519738900616079480958126736590518066622402968778400678087994362422603584875824697859650525562760487609674970136221045447749779459068844769137940320307123883741428888997038447970834237260851687313671882811075119668549343255145460424867237972173201427608704862692533061440515955069183647531511616296148015503776996210834891709085907472791614963607037778338357668146711586067531174935095122041959110353878428470478058063476129090698694424011542263717451445336757296959069493301994298869070815824006122582573252708056243543383298401762449128430572911908435184241749868557262986878252423918879590456865711982733808162539298159975937659031976319236625965718588663649293672839569423246161122644334138323642294002480533719926897476836903236390487174832706580458881542030158901382965762825132311784164625285578184658022650149378687545635438439639698937771659465341513340364213884265046804632877512108057087422453139948427775053437067303868797359234689543947444848186182457831429202020398200559901893396999886822402170653325561883064434189091093170631085313284129126985579459738939664205319212888962468580415969744608474215491739029097155869328395836101774833779331089308788931873577895741444896173596)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [17688410493397351927545226101551043,63079871027777918300154897164775468237370447845326937289289668,28272492027757745159313268420026583787059696158142817652092962295399247854,3451231936982146625892732961418131987323303851727561006292591927324671]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1379433738744199939181654720538665722348815032426109403351912185570619779394144213813578814388307418495763294947813955958828517176745689527838375484269897187124589853699006036366716500273700898040302218658068542619376837249931455824912535016174765637825565489160061810506526780656846319853305974247745780704644641734127073122376021010570560289454772038751408240146481833794216180564329616162349963413535787052376958012584280956858852182796535461408861288642893118457095094064531067641019630739927192820174803049572021065309691646041569373070180762422372525377975523775629399809626163002473990737931564398379882804450316110643122548717289017208554825523118073348172448427769885889752807776706663561735743862806618208393152680765819040532733694440424917962974243597314481547507363309021967312768198091240687671807810584019270494327722579341954494332366967909996472822305716643260089157364528876664964345760427505660521246228439430243881954154564520157290879031537130156302592037107546557384683710752399212832024754913657617949885412876488483598097925486458957533149914108007131848981748972493811111739958782188008509528948798633877656220926565581100172976630301094405522119350423519121949243109288107312392903387985597413501362931155298518244344298945046635946993589973093235684387980438016283130939550470851773591821649445288799160687112294515198685734371466948384988460962683319477448245620942031994814487886462614223613456487483264476764191274893559844827003026113666682727928324060737489618687568757356385700507426285093511189745513550570035530618467954997027767047580493492125159783986168676185337371208490378284120911060002116241833377972038484872875846555945596594147595065526315910922404475532373173145908913625464935184062678495381071285466679610430514457644433598661046049690503879696509644144021731696838366928891504841140620631716629253212485146154144345044575516017854689005187114570232331825115481637036337705834037415972827628690121416979593469786602489148966685964767798465091690278527522558264855159871991433028855646002282967715376066085532087340656324258099970685510625359640589641117077501524428479360737227667872738641305287617790744023834816909029060592107801592293364865112619751360850684415495062654924968556134225706356277191008645776403300338045040118135779585467783409232064095579146827618698653720882102466527785777044030110142641766594360428234492659515797933777253202937872929111719075899755402487279712388309170768412879962883459401799942434552261366296316013168647827508926784428568644485836939116420112014076439708784713445940458920590758426462039993536263968919941228867213962747422989652598391954689440976831652976179852615131705812522874261285246531265551271920760353411955686933379930971335220650577567112503225753842461183155410609041109880356273170384)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [263577856025060294978662813]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 414 s48 28672 (Replay.Compact.unpack 414 28672 7192928926519342868436526970757090504029008750884458087327460966046921725201898689634536587352056022477967028780322188617283226964176805537622784262522856355338580287485792185939042829084856805910379924706884550482309545292393205001257072765784605761226298396919612188311023143751382660492485859022047374987193423118013046034545174815167653876615513208799129008796687197400811438470533064064179845598915344326649155153679646392141141614328559211943367618942073185244591873566833391348835803046981538086468195776047897467148292927219830832948934382550720938564665100685630565599151171326215507723529258308937971431495256064132089545827706495273414282101207386761029542963579156040528431844942068471767350397049668448907686741721002429976949897141208983349091659612942594113586036544569964200864240052402200605528016871822424616078626414067083001768697660818228462596825098118592450669060571388339970427858966540000075395827369839479123814552821639674383902125031723727013235143454777822319772136046699538230788480558602958691141049505418993304877839915377076979528434815094541146445227025581397676606801639244105727889332942160734680549783459004279410285239267794243708368501194274436571375702392174153142249870876462973423501933788679180025027861630736805760946586568454300109346979985662072015588173794380056557327008806339702214194534102040506265576717935545059322481768104995845571747596530928896150081341732610601237558074856362975336174657261120478928917706654771637336881007972600280113589213939724937572838572784484827169671317661801499195666707101063791149367831599708771924922690310733205447828192296957940292174499673971244236593827839676999407256177913563827143966672582932169492956486517672126931401098761781220202325253906352348446742197351902657233872648479387709631296517295698031874026119913947099828232987774056702558970219602163947925813503410837916056935005159846291042800654555674846426576617087720605184437127560127268985301130678690419625809987347430547137657073276344150940372464863037891843552445550809636517766354369963137090112910243663680042364068224271503752021216088481149353378696628439817754315043439292426839012909999767378989781253614198340664896221336651088577009796098231228193789163989899933507248275749444843049918636)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 635164759125985532271907307449260645411764474133011564026048544768 := by
  have h := step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))) 29085
  rw [show get s49 29085 = 635164759125985532271907307449260645411764474133011564026048544768 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have bit2 : assign z 43 = false := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 73 = false := by
    have eq : assign z 73 = true ↔ Seen z 8 1 := cell (x:=8) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 108 = true := by
    have eq : assign z 108 = true ↔ Seen z 43 1 := cell (x:=43) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (635164759125985532271907307449260645411764474133011564026048544768 : Nat).testBit i → i=86 ∨ i=120 ∨ i=146 ∨ i=211 ∨ i=217 ∨ i=218 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (635164759125985532271907307449260645411764474133011564026048544768 : Nat) < 2^k := lt_of_lt_of_le (show (635164759125985532271907307449260645411764474133011564026048544768 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (635164759125985532271907307449260645411764474133011564026048544768 : Nat).testBit i.val → i.val=86 ∨ i.val=120 ∨ i.val=146 ∨ i.val=211 ∨ i.val=217 ∨ i.val=218 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
