import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
def a0 : List Nat := [43759800321,6711447554,19596349443,11006676996,41075380230,45370347527,53960282120,45370609673,53960544266,53961068555,178125447532557,107760998453262,178129742630927,178134037598224,318896762949649,389266044063762,459634788241427,354081671909396,389266043998229,459634788175894,389270339096599,459639083274264,459643378241561,50583172648986,59379265671195,182524567982108,59379802542109,332092513292318,340888606314527,340889143185440,54981756096545,72574479077410,195719781388323,72574479011876,195719781322789,195721928937510,354083819720743,406860377853992,406860377788457,406862525403178,477237712031787,85771840229420,94567933251629,217713235562542,94568470122543,376077810765872,90170423676977,107763146657842,230908448968755,107763146592308,230908448903221,230910596517942,230912744001591,371679764320312,389272487301177,406864673345594,512417789612091,406864673280060,512417789546557,406866820894782,512422084644928,160547758837825,178140481818690,230917039951939,178140481753156,230919187501125,230921334984774,459649822462023,477242008506440,512426380595273,459649822396490,477244156055627,512428528144460,512430675628109,24430153806,24430219343,28725579856,55572861009,63089053778,63089119315,204530908565589,239715280654422,239718501879895,459650896138328,486040249208921,459650894303322,521223547293787,521227842523228,486039173369949,178142092431454,208928955142239,244113327231072,208928418009185,244117085327458,459651433074787,490438295785572,525622667874405,490437758652518,525622130741351,455251237245032,525626425970793,490437756817514,525622128906347,208932176760940,204533591281773,208931639627886,208931637792879,200133397287024,244120844341361,239722258862194,244120305373299,525630184984692,552019000922229,525629646016630,516831405510775,31947657336,33021399161,31408623738,33021464699,31947067516,31946543229,31945494654,33020809343,33020285056,33019236481,26577834114,26576785539,22281818244,3664450022650534889795930886277,66311590022,67385331847,65774129288,65772556425,67385397386,67384742027,67383169164,274910391472269,266113224183950,266113223659663,266113222611088,274909317206161,274909316681874,274909315633299,257312834621588,257308539654293,547622564827286,556418657849495,556418657325208,556418656276633,538822176313498,538822175264923,538817880297628,279308438048925,266113761120414,266113760596127,266113759547552,279307900653729,279307900129442,279307899080867,261711419117732,261711418069157,261707123101862,560817241297063,560817239724201,543220759761066,543220758712491,279309511921836,274910928015533,274910927491246,274910926442671,279308974526640,279308974002353,279308972953778,270508584964275,270504289996980,560818852565173,556420267086006,560818315169975,560818313597112,552017925607609,398071264022714,3723878398533908750322635641020,249915391432600316959178955381265928386,402469310533827,26418385896230088249541,27008753821368175268041,4089534573802983630,411265403556047,2525657627678480807669109723346,3723878398533872721526152499412,2287973139692965937119448633558,114733320435039852059043641884423257161977528553700,20284291498606783281853191203492072,24989840239634093041704590017990894,2535592585819890375165622128880,25475914766627096899847910121705713,113022570738,35568925878272918294774,34388334222364423721210,75975725308,225978171193104351222588035008044044551,3070233960267881539989504987402,103893209355,71143887116,124232813446966944188149453422171183266167672803606,567357127332122,38960820608334628917532,3603249178610241822,39551188449896945848608,3098819629918097698,3675280382221521188,3675315566593610022,3711313577287061800,3711348761659150634,3711348765417247020,333675922930111125498958125,336089347386791491111817518,336094069753274360757031215,336094070185619924984598832,340930363327552033328271665,340930363831955191593767218,353021097515452191936155955,26566410312165589324084,33650104151658133000501,355432160788891122726408502,355439244338615427194229047,355439244482730615270084920,26861594246142497984825,33945143970446965805370,360275538129065881879253308,34535439789602838221117,34535655966782998516031,120960507810112,129756600832321,116561923903810,116561923379523,129757137703236,120959970414917,120959969890630,129756063437127,129756062912840,47815474015675051315530,47815762246051203027276,3819501138447864142,48110657954049469682000,3855534333513404754,4143764709665116500,48701314078768254816599,4215848693592887641,191337842970970,186939257491803,191337304002908,408630210234900743977505117,226526510551390,222127925072223,235323140444512,226525971583329,427975384820241810414702946,508035851194723,516831944216932,516832481087845,508035312226662,4305826106662457704,35273327472379380404586,3070233959382329738058779529580,113023684973,101212262766,3644649027093734715112788857201,4139826251733796529286616453490,114095001971,128159419940173982030434678,3477198968454582647,106041807224,128152926073697919178445179,104429883772,398962198239209832510427518,102821106059,691532202960220174630412454347890863542672,115169989009,3060328026086924428792954491283,3119741889989765757008772010390,110876397975,25151356629110853607109273890820504,113021522329,2476109802223759500190706930074,102822351259,19311171596153290128352630305919390,102823268768,35569376273417611514274,87048562582899218348249508,3070233959825051595829419381157,4341894499788001702,115170054567,27747505066844585657975383476113832,58441194949686898069929,25151356648453666738968737533628842,20771554662043051476821303970763183,83493556657,110874169779,84567298484,111947911606,84566577591,5442024358653394100152521085695971476661768635,30830530399284500837764649860338108,27585315141253940271372244104417726,4169524721794883800937960509888,642530209001119204771914347996292357755329,102823137731,3793203040733890052310565654980,696978715322273219143025261026268733772232,84415795587345972134682132478004564427,85080409585238431989793608843868180945,111950074323,30506011840789780536677430304969172,2535573241236033231813224665557,111413072342,102286266839,696982703330828670541330989334585740628441,696982703330828670541331043375582245818843,287752387290192760381084125,101210362334,1010230405321830141081739137507,168166328030740151380266563952244789734,3855347386736611815,3070233965875637697401241178600,139590177222473227047883006925876923121614013043178,85080734143412216745472401551610253806,206039913584936920983415799535447380463,3367337155829698741366789116400,24989077542822864908519858592715249,110873252338,114096837107,3080137487223749159026731192821,10750260563047781441628968149718595423750820348,110874038781,3733769820882015423174544134654,113021456895]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3843426055126350194250345672186360654670658764790090542175107042552791767946586159155858032580102965336873927838218996733521535626476933189090973187577541182929646334238252226452224388394908929487373884343583933655163532922205155169327101496656132200542041845188255962518864826103563927633889773495639809307580503888272402777474580123753618605376437289083788532235578262844087238721736103911771521935998039453359344841405473164694532467558730931025175866293966075600479598948624907693063881659212902291562290449263687455249778337105962978658669725369247775528303605113373222319132202081391900738600524687830501732010766273769038891890829254776955829468961015279834469477683722497229473382612650380767317867378741701386825024240438616292925423944334176322745988633267054108129572977658271201403841173882029909126832754425700891479429717395059894061740577272969058512747272840345434256794968263057653250001261328068161824300725576654904582449437929154228640344043783692202960152661247604825709219686933174421830167714525603324617883844322390895324577813516848661189938661044473534967562620349626299277409493135722949465384799385949547919362634372378988170871098098718915529272246757562290711539361472720360437029752033538293293306565959095862956238140701542971949928268872704877468396172558274725288884267279098832917672023273738254216276533896417858188900481670483666405417493828695106623581872753337152529273418237993423378881988754030675818221279886700590637685809875835168875290535321440637214384444019153057488411278671281459512924692018487233715488294271834820359184256386731411817154038550891784280883492777863835973083578511530461452419677399077010131995111645143741721182726316709693383558119270548630152091399900698368747590970985259117045184691887225645738393378758521213532919066379947664434263573000733205335458508828265377593424746228517048366474676009963779333194982341809069957621109739403230764885125473561662757396137846578830300609413418788318487486907831612486410487826400438510966990623711617045994088149135093215538011240731678543615897802843305074479989298387279827964329419337584569846368360445869120827424911682718016843606369931720505892502412339099499631358903871307521903210670780217720843154021990338254561975965163655561448498362861279491339303742972718113630038758005731114266980987057815520421541112651620369091727197227186716135256021209996453702014271390709565041814723795638382035207580972373341823276546535535647216020909142915134734585506153275027022010238356819736817688677182703613655689327306958135275742563447736380300894760273399558530305255043917908999862862554059232041546631346017277489111483994842691255853923434924408227901503451504180074281054092366671766284632554923847451382409535987054182770173133328745462375183954132823483129515427549152295957294866070502431938524317496687967193674121613111863466414780773865159140455283984706307522374182403428919454350528886290694015716123303124089388187588204885179282887646978847006839926855731419471348645081004457280201778503006973219373964643843887827195506036119555213472686496844730431290000794946112361435178050331674060801964884082248900496474435853397586004040326788019752089450031565839651373521006316343644413745102119138996843910333757483907828478396137815016702934323274022964266714532943025316189327478675070926507597811475507344120661777309760981002746574046178822031190515998752956057013182373750512438470045433689209904469657322474351023518484384173551111066057084233367045840961286975652524383601478725402513916370440033416591913704766210511493731814570464363274525909474240375475717943102226434725299413579878798689728801644166145531817835638364653914563650488285203795303143256110149777657551044956165583676128435565194686556089085987969473646196387644329645609491105685554873004805504182975862148981236126988122303271265035229264625092293880878372115267373105467929968774806921044839284069582663108535052524276185856686778224408167396144638602264890552937787393786801733993867593833976489902418136099636988492451704256683617720925462720856175942204032137137174991077217920741833221548126295577550329544095624593410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [82955899392,2535592580064145896618587558402,20771574470294229302011635870470659,25475914766626949073676149126500869,3387146614605051960202877407750,10102976935376448183220028320195903705259300510370287227414,110875087383,85080896392781895029846871741784101407,696978715322273234860389243648972665885216,696982703249669319146011483929693956575777,3763604910925408868345193042467,3763624267462954343046103831076,3477198972749943333,30830530399284500837703066202313254,4630195248981086759,28883389355890008686047255474606632,2535573237251032055952574419497,2476109802223759500190170059306,2535592586410600569467410289196,170160738040834823332775934248253657647,3477185776999666224,308311358446291260796277298,302259497341747723753034291,302259497341747719458066996,4233768524702356021,112486945334,3733781919438451563085982208568,8600692518713758092571375420576316,93181390088923672619565805196524728480099152073305,3387150244924393752633692328538,3837508939079094875,3109856503267827205040684044895,84567364193,30830530399284500837764638853993058,30830530399284500837729454481379939,696982703330828670541331331641151360602727,3369033409338675816,25475914766627096899847914417197673,85080409585238428742427960376222749292,23204007592449161826801109162463853,23204037341696174111842369117295214,3070237594866759871129879515759,3545602941995052142389607207536,25475914766626949163754738743677554,60064508428173338612340,38223563444901229498997,4100212171067032228439365915254,3387146614605051960193750602359,272501313364277985388503495721095991930,3070233965875691740596769231484,36601673306234560221822,208709323048358604323386936292168143493,3119751561396466806824578519686,18554916987880809282425836801972385876824101515,3733781919733707576651456385676,696982703330828670541331331641142769619598,18555559510109817453162122857941545811464327835,2436553755751270367225032512157,40642308725192566668666403685792630504167426624937975296598617703007818443,11285511105620337420715971482934587061995737889,19960178992909348432845719447638820,24990355134419517479156906258764587,226092004878982929274606381,696982703330828670541331277584759812526896,1677074349788646007051319201215826296738610,4035491371831497524,11285511105620337420715971482934595858088760156,1677074349788646007051319201215826296738662,168831915732862107413519435670656062312,92450907184138803233543301253647279328324562097058,556418653623204,92450906944554758506158372157622563749320906412973,268409573888073368427500462,229719520261562581226329009,1383071053683586575675502640647921906946998,568964344662035234858874845291596159532478954560499970033924439092384658758120267243612581311812505867245,228897911684996589853193097280443177978073667916153323866041849566101763429375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 543467866442795903969118314000794560369883420111392743789125531604729341429823497115819380771934853891885812810626812102577365879979200133032563508592069362497434001644910088952344940323095606706506156282510076680958752641475827557772964326816161478315485606877547616555419263069494607897098813256957277715818314531060832902894409076540206069543855120431390289055728338087962823909384734073717846991127853295101435288350342867111444441881669595322743700562465281910094254460382521071190959641614627818595294508691592875423221797105536754174834527818050853964920272900320506197432754468789868517280488466562845061672415177746923155038873821954953726074549991463670782441518765417411072451320728188869330617022420521861281368773481972716172665266589577170942357221413441599891606899107011817166043254126387060600001210144320681977809027449000947697503619113782982514371727273936821021705920386050436451074250469137584259187968849332552057095868388604245028399741706982153069661610433036955787278508693379480591299474407767965513156912562945881199944695763349677778441312898130976981101691875131906853253460244074749607969210616204920720323615580527625445502116736216113862276621310169142500182166157156249033893126927355369047969158825348763837502149925157648417779033451110581623766499752525778244061043680608176137514282081399004256960837121664798019803149237152199516439947310452050863111585116847188604667976565443125407300666745855063641222985080255599478795888904907425648241267075547863665918452186116227041314467183720026276471789375985874375385694894966342076085782387248837621613387623302214983220184282637344304253646703551626860288077892596507011270669270301727510194219091339467277631984633019097753155018357263163214691921990085376516772340921272608261015390348248932698235510901121306738893468529394261316394018099307544412027048284073593078552605533015021949382244370340814815802184917283491084476219021981316162974010064147602445661119906898233947487041969846010178141050686778230140131942866112370621774148958643907281979132080811811040635391544116932536138117491962447945451043494633247492234762772775482284353665785670860902762633718704987329475351834301175791584685416941182541384366413694264581763143933693453362689553622132444281362609381232121679602090957257729226251915017546658149487435115555130294920349608020316381719821537051491781150080231541547351730747978889662242555224505255341680289063565000937606833036402462291636859093621459199462870254633888395422010525180952926354415412301049023958327278756859976106302906205845130864147055097516636083436762587605127500010884830941293482684548716721753727802880495676112589986461888713452813342471219088623812725077320972231319114015038711583037623014934232445432637761842746940000561888030395764600061634898215359096660843726198245426086449408919406792117617759479256520383869938199694701535753078660736562979064124152798157709374871205323429330682945142985888390767158094404215976746527900628811666424031085670366976157)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [57850538824968112935973,30506011840789780536587258002904149,454574852247070194982982745,268409573888082166668006491,297428516934245598341305436,4035695889584264285,253892933046530587658666920029402666078,5082371246750018094610379423494387005933845391920688167125771537585284,472702687369727457498829958,137757814835016980372136194797914899116792204498080,939964052963605136430976316860694142766222832213169318,30992789678531565876414271964288168,927959281324822378919467654477123963538630870933509374,10973224405721326509803093583754330665767048453,760351352782753878340561071966731363163117743478773061,162846089336195202502201779114128872870,7700185565362701071477117840137249236778696047355537823150,1334029846118831575088478542330008796829129,89527279265380888116272812746423186295790494979541,27057959869234110315643697015898017965300219810126587823068483246399854079]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 71358904128528612938554300001141048277222288908379410276719980468602648676602428811486193570718913397996601195058480647037839379182156433366227454755636523118067044417755491692144213676685141901704351749447781561602771550244869007910922528419868872737285134233048350190662861149397742662867393446139015464594859391486464653534474448877757494070854432683354449678166055420521423228592775745702179478438983221465174391867511352523274670716902575884514596581714781539744712117945439701125278816364657863192064393872019953127200691500838793642219546063780033060756955445042024809661515109148394972472500743702273515173884923935999543801854067938432186415914700026432224701310541880446630512163279747495784434508545342151490180344648774580023775754513870966472915338086410589863971352858922658960115459105062604990545645352797747224317119514552416531786162016568855956490261706242542890953305767610246478340809696129445300854623932008200915128235281208591192324618938434019428484112199018624295774282842275564216379190041628575997354579594014060798857489452973252252834106897412106621983747417929364365225403673428757387337133846078146324682230345790938281660298030263357055167855953158754684829977784326111816767572775441689318622015338166250452650417982925031615504037695571943003927962832113268412102668221613117057504979484101371033124814969352490094233551515870229485962669873530260846418216121052763502618096557202847085975743567271843391653698951373275900519895110887368916888262426140533127737247155942444054034419809460691647263491736541921305460770358679611733549381968982968915737955097324243763289001656488638277753577146245776813068943845122163267135256231049755924062028628405684357018952555193986180415274770885205737372278534348725797387786386038250340776883917463690482063721934510243113815576713490586947057478080906100128911212512580544073490811182401160232459671716129275778361002671399111918345344939560118217724224928562296811083296659366505723117828661095288236894068038106254557437253487949029068381682974588868915563911193640654387646718097627627269656313585515449086981968539140430427530373696986768544891696056410211863923304195352559208740192583000545021078206432672067782001163898509202044942037625766763002553406116662043277331066686433967923708924615245618087691132906277586162331258290423130631556283925835275080591520739450779764082696284404220744691509290437939383402708324250709141675610462729466910863037259707586663080196649425223341321418369763618851022499963918788620973494723585130272221770335226233689761536908799062041558338570356109435375496964057699017292920793852101522864758940768005460306323034566926448205299884089719778545079525911679777208075490006832855624659274951198335265918126007726119114425560364315180309140179272508)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [229723504704173346464896535,17039816676437517644201890550110716361097057821,305886274782535427839071862,302259497341767512012461687,104432244344,102821304023,13471011355672093955103893530781914388577621728,36601799413621734381314,115708040963,3179184781248341435964895008517,3070233959825105641224507430797,25151356629110853625134670737807289,162847468540048250815790607527216322545,2436495720376259463441191376882,297423793991242605182687219,297423793991163412155930613,297422907880871151198377976,305886274800611399536580601,305886717558497965584783354,138851264668665101208209990627986331091453886240767]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 300890195972772919727755102561652012016464102200724269097475770252437164964308128135868448613591643848406349694451237835355356726734534451253808448169728496059703202820880914830858984578756604558054629347058592940255898244789094262573010399931293314309432320184969492111406181207891394907274422584566746078876056855336459227685693392090735129854348325567623380384699938677899717068911879499197169637053447611515013015914102841573126448346355395849491389232486358184469352882990679123071075309173685761382619107701158719751001441160398065986127152916971466671260974885298201526913820731851712135066076044748426493393037410841848834277213378957963588039802839244453731762676264414324902942307407250170917730549959303579926759285119483155716178586421895056713264483073793210019436517475996560771995317313720045916514246305567773797690949988313050144124524465181560771110430195126973340907890111115115205600947601187701697878643725475474833963971109923165299135951662557556145267412072645856796136588807196931103132032627712545308732718848649830914695705782471759377235214431764916809125711270073964666562373987107481180433247828273813710772438198783702905275221735345931859444986723825439204015974259987660404561195847093420430578373021802116692355266595419915164910315769567952940915795378335764325844830692985015961807709393043857362380752773181968435588884179409893750475282866328357017924549588506695121765087265169522698183428889243519255196680740485002324248950599261992534863208263181435409774988803779162257781459033094939672387596969619933415197101661528369337558502538238887339508439805786974014528941680486940849663165579106839799997073754821880571373955462738461111288257019420157092357802887543321380003207491341634707810046061118477529713142370228682697810730741862780349243566624311393991397939404814516810988952176085044373120683721266702724886631842925417439524591359249802006232341193570356426736182041746045108127430137844511057508783840844166637513058336769287136522646193287340997395977795701792632654754312334725676508373751232907935526603612158199066920830566911426882955816149518127204045423774914629438689102891965407662682426988651629805557599527921536082730845591113731794004780408105880504955801629862152188565371435206583233507085749874909836713091365350166843855659993638913507393109870777537362010884168295825720588602105378898766758616636269669419364530038249111693802482674706774609715638428824753808003932819205844838184269148515714753283373472297365797565840092123018252716334936950801060882232302519581479480621460544603547864912262186267118129735618967341811408669874725892323537750182248952029736490136413723571866948676757535509450652344182921591936609553377508295511395920825858964436683776973034265733769928608001765965254477474284058972200)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2436545287220325404174139758592,848832104044549,855429173811206,305894538869810857854867484,2228525421439308221874967549982,1881896164924643589893055715360,866424290089142,1334046459196950933266880681557171293821123,10304672454430535894237585413511365,2436545287220325404173333534918,2232337407897719323949993558984027379046720,89893279204470194731969897720930217471129450617214,4090296559280619463344416561536,89893279204472853187961467552676025085250011306441,18377148090048430419558698737379835849240648169,111949289962,3733767409819642805337719970284,3179184781248305400570537843182,6032635848647041563126094887892604176413161766289155725823]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1555756269768918696249938671322637078122588929636130151808023351628957308625114772660540674776466063752230101657065000778950179041587068321268085511832162130295377087695273618806652059035506763671438572671206367047974684271801472219755281083554867187629393732957606630514380620896229115320989838187279912159545691701679900338551840447114288716343577175282833589520511677943505344276944792352302481949560656946051637590078294005142565159829388654679155994240939867721252084597234738004649609056212800959155108571385547921637416436813658696981556785870829971666977120194720380845581659345179200100844815396702428548588135839090801886339984971261355870976191803261804049286260085447407933432686974444936313995263926298338982460969927250269949501357615185139628047316736736150889286904040653095431984305084467399638160715701262125065413235223629797031518618986313966432679213907379151847581612210657372579628512910594259280527845039478273245375450947623966327387112552457243338345739817825350656082641923905247208114806204391793963654913665093709147801717260166697352679253310493724350361467567337447872896343863278000692550433949686365899796893422841965796199720951937515015042404875236184048134854436148213156969622392783398248060922417126046587857125867521299046581955794903623174222193284502616826445603751201652585340014783156372108466720898081668844718379287587004238246212054638004165870571430389628034133926264017357373850328930091861621696735933585651875967109494504811334813532317092969548606083716717082968653780841786051985594534111942750644854885747506754332332664340773308516076594820050718999042556071501631814526881609995777908174550368162771418725530473640325069579574074161298331978701621276932695375388857251822771154213968659554021583502259991490307409775992415296382814345893805204864519111179167154248002386393807620459859152781462473932290756528220481013152304907714694935294795915011513766200289922539620864617016992456447730157468820312939905598337459770521373229215129632953856155411929031841128701316589122455436993989765532502540301500168796180985051553660734784855664458361920081342398217404425973017993124670162112466525066715547500410981079413509438389262784811260455843706190438315861075763642991001331020801236831376459891390562905541197213800267643706647205906757427692209370899088064365079183704397886317549099164593725395522531198531584278126041214695698605534517836525864476079990601208086535515651119821425062409293060239434922021152176962240313288293163788537045532952081118010884367589333289493236876021574029742232331741481892531510704918600987285763871822594213156808208315992165433946389206151042270601942670033200121894120326418114781983154871383634836854036789963941475408451468087123586556012022255428473527644430718562678038970195244874052441477066)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3109852876785516261938224765448,1334060422744161026460677909371894882933273,297423793991231611942410819,4558137662456601246,25962752079892577412450068075027206,162847468163690299471054755303928535815,1334046459196950933267324304150258959948660,2505862676308218966950254975939,107114896324,313124479180596406437616582,4053725705950600135,33208048929988852325358,736405743243057946869392547237768683228212099754138623]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 10571176999119238993943324091366897942111886342546810133379763974525265700976767119062485972726506871769397274928270046553499893714274516014877898541803653378503110191414572414711394168036082204244037194739397218353342188087091716781771913843266434483075585299358053616521661154396668637380179093607424339387052812686250188332862195270460914079872975151500812913512789382685513424932113707608024690062306092852585541627029805887914788499782361871849797011847606799803196688586150549628614422733861560454310940731904447709553494977481216906826546114815968231938445640910165306001792892745964028590654292224556831636950209763397371884149272861778009674012639266352437287289216752037261366630271738129915364370028073629183063246245536699754106597911157305280632523091932023188908995693872218276691987183042197917868829222168283227864497377432245195782729688751801628718292717793908457544053531709925435444579838075717859636821886497860170469249274712830063532776890965668895878919897386444213475586229904144683274500506053436697351271578655061489423294547456756580780949474389570298133548799651873519256248034984088334031549222209397003757520805504804377807073725634438639504249296246841522333577947441953242291220017171342477963770248444350490811881718186058737728283541541955230724182315918754588021656824264779243123568634597944785977474598336836801278040704205888799322362725950045366198384917462498204848707670845182615578658839234508822499282312425228017090266167820071904497199328427981179206911410795702985353535445404752097879473591454926078097986785402845153770456229024382160811367074574890709496639534073068497108313589292084811820103352986030352158191644228351158574806978437609669140570224260731030777391877266941112251566450400146378261766774816205360803005930711959689906752315865147406782135746991384213930633662270778310195733414208766865280803170245026345305563757897201110520907271680613715196781332192613134411331044058571212746103540573878262348730118019025095987116307662813845160865995425257139529923200825374580141266840589514748046584676699020660752187385605499502326313659683989629609402947650173813494831347155607947980318585695158251770305626153995235925443006057958726046865403013216837704864637759068669828733840912515392860276701826134157641081566164581012830564241130926273968503144651931223306459878136108960472162559037652967774232905267149658121440702125175974221442431412064721273205753639327793458929926521514104722678132358181473496567136152402929586409549735091198681654565898978388102336614837827495746116811850327463278087806269138911591494531674546381154802121977998473492138347966547334808008690673700326094556244999032174760918726077740353481510173657147576342128735081058312249441205078371582628895943083540262954632755976653304995462871554242799397)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309517775130387494726540289,305886127208499248432323591,3441152579250166809,166173459246060642724182800826098097227,166173459226252392726408574912731716689,19878841328575476009650237879000156,308313424643772492255566957,2525695102902987069333284625523,2436525944407193544710496951439,204720989290947784714405152535094402231,101210692812,4268572015819476077871829359821,3179184781248341435960600042702,204721639575898661167522035946795474129,33207904792810544176339,28272990846016283335115673438627373497606281754104264902999588753951333611,4558181611248655596,19960248367123705682864207402867953,297422907880734811756535028,92450951861882360143641893144755676630565774597369,50825448285542138356291548973988656632482748598584026145922512,28162535933002233046462553096878869210370776144084028255173721778042084822,3410838096733480529221918881474420825853866069653116340066629103033844,3119751568480881327823503171063,27941585688435047574691951902566842521770090548638384641651755069677149694,2436553755750459701697770135039]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1376343859082242368380557248658935277088872324315001914324317432586600675914103186996033240131120342717676536267295031207797835103320627460994933478531765306910690230667250216289025529496409186066520742700343511833166769914511746785125300078310471023608773826543299624973829533579704790037432648138631867705468047204047957737495774111592343962902059322437410475986035473405800902678510961744142532421413003647448549558530795704201739588746999968668067664626140758911238050081835874152460014413333557715455450685566205747270170348190484880939447832949204937601464954471012735955717946285728099848641961778161918061033342709527629594919472575565286157211397941220146576141237324835802137150501698334519067790238074382142601116985951643508847330475123401708513062461571072875832213231500713883905677013248166108204813482124128117758510050597326459420756982822281325502583155839805908329370381048853166926298016885600526628924349548134868876245152819103286501185273431865606906124728638816707422923997408773219387602608112620081254886134510158454070436422162808213896610037628188987396370143815105731654845377359311088530440218287418850756897426455542360613552126403745361814835914164235563165325408689191395747742912691075622500023473819041765188047505720538815047485694470320479638765981598032164886975262863106389117435888918914404405436812955207853423700602101850776037516023224057632685020665098907811823961357313336120363189299838797716815041979888345804785761183690229831943057707169350117726946232417556959262006871786020130846482857847107584998202326069283200707608607304081301820352850430524147749352512513618938178021449154636497561867004506251664764365223043158028843576469744854788621372746173779007632736981429598360420638510611052815011823229437263313449782639550962509119558899191791997603032403382294767569522656591889000560465969264317007243345596995903687965120923443809359897833035116844758382658902415863551819819292406186131549588674057728613285720150179350460447651194869489907191388712604689499149736121525944803330262998392986038387539808731866490492507800035744036342243642234950268515457773491319402035677371949853613097932955824170643469188041525349332795212199058376423063686879361489000218105586895654999340388011490941244594842870121051570039325985147092277441110955266595875180127973822813249395120157277963154401235232684763965849557418954077962779656027543424758997063587606457683870199459742953514146352331890181300549083564037451175167965207079443575380661952237694193192362359361952737432356791261344234602215159389926819093378971853209372282768467907684838316145622918341137471540211517734385860871739509392131996192173634101712597969274397197419832216335215381886579005199885286281766370290415671622163311807494479505439782887945958704660545116115669218585902989120093580317)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [204721639575898661167522035946795474488,25475914766627096899854511486967353,75532341398379903987441628529558633796921059410672290769935989,25476548727336052450512877645110904,208709485287821148207919912448893034106,6253339164928025504914231411117111155441736752643764559507,4594091676042731162,25477232090789476877842319741460130,3070311339341756365707754544871,319173093982479522598756074,80427705902265829152585056978344517357,11285511122237716024959816925272821515236581102,37635375470912281026288,163513786309909755584467315408288718581,29856974723800044570508589390012151,404843338924595197637643817704189099728943732412123989833720176551,11419370049242648361624268570009117486297685934,249914741236772660411150291590392324020,11374719556190340301916719900503023323338874820,23528615266908756793070460555337670,1125519594793703848458850729883499245504003105424678867,30507269711186178832010646824689622,1125519594704479079620708914583661101415891493438889951,1532034087368943157864033366337450640873110282334700660004646612363044194959199592554373226495]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 72257367209972840337094052121308150610340474384922396025336951167354937147019841775120687005317501066813745598047710670117525172770972147275084312760117904068285844973814238340797377779611585255257158770542993329464474625570905428056008660967447361065091483226300585381601426534434195220803603346566857492586481044262488255575612672619501621668204119023146078358801198521463235499001449120715786385562937882580937943229626926397623484279483049407170987342003966871374271725945209207873544154767968891078761221206205606053369108860059937227358964589883320387854035147635521002950974933113139788689519490737888590828722544901995352441552696804976474159978424537109675840977410528667880438396882592276932944630437645637122785567895144078589159124431292786550409123118280423692927404444753190801373169623863136839401256452669711483531591395279960526946266712391451039981178377343682663018779946595129236087945796293103957803838237555637793055343874684161766942476849438705085849963097712885763173798009336246279382790793956662893238986272809278401565347488231875531160477952846070162442348211499537579698986783681646016550030440301750822078093401042129161334172363151932328812036657982030962525664398480477045602398684927643159971315985271223489706843114904058563175722727253888008329929358618477214553161220776128957052970002559409948385785154629716953274626929016567265431472318513650777994791975001848339462718703467526508802276421260637099848454974091752051849583060495527800971153437695463114615607411304728478001619904314913721433355170281241313594927905444609496441036955937488066412815280065953132325768235044651078756849963085077980570040981677971186371940431227744185082474059340691284004501146897162872460357302243221834377555028701838612572705409386299811867530489545536956979333194508869515014310938139002069407453511387437739747394130580230389551887575393136119082953563382620008177594804928575792963872059576665627333559039848967571299001884716217906657981652154203168197998097721976693655491211408121628316986728950806941251807274762006512065769399189295230919722822054430740191126138226714386504589687651286819984966307519945351400663759109336977269394249540448533173796803973681827695394255432360984047541351988569660852086590292477386660690831296084829982969261752419766138188909425260558506734326185395422422063013345298650815479115300811010339136548005859030647780301616643362706804376901679975990048004271872322387980365378246637603066603012849779375153453274489959478374129995050914081386461084477437324100412614781475966529989328048135953626676372565048807975754296325239364294057424328618672201958266850381312769477717927605530381211571666538973916258175869058395153935308700397735926569174297001924023096087067497915902837299248397475317968183450907838029)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [374784861645812063100149884,4594091650541494399,57259990729454504124716,57112416776864827711789,2565098810699868689145499394351,1101574350763281627884464444661924412395944817617805621,1334051781220715342743479312750593210491190,101210300727,11374594284419803207325071620837535629154623806,1128509094876195720935175210284496355189017895113236810,49419352896068749711626442588165860392906742162783766375211461,6253339164930479044284727490294125401822184705547711193542,89522684957933789289568121389412651984757420106184,51227280879317213564963097130846384677402205023201776673137102,28162495493082233301566430233212417900266290174254405060775056960369631736,3437804625620046417561984679433113973481289816299075491084082577580543]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1068974622015733459329788547246643382436810928935384783464847554952647348155503807039226323490567774853571217583701198650444947000675471301201742735002785687305566168276337195264957470824976604588213839877647269468235375211923091788635496334038136679822114394758000159499433312329187166148297956657225130613675320244316774579793779483091112509195059118149250598670181929898552096071947632315254411651032557148875482281845904852607555994686914813107331771707940377103917514021958217975411279042367695432132139599135827906041082660589335741072143287511114473922853241770024245324965479233672467320673285006730501093710139875124679733835682456435800923403157690777666227395292675617909983328601723302739902451814754406174216105105460018268083618141897779600925419980575295474068403223799077230971801165087188891679318003416849396237789144365335520361165596295177366627627905314855797396796050042126930929186234958066032943462429096150432032476785483227521549068427299022613693753774131063143666085360075715509000576047184518027443261509659314893457784655220293753787378084404819782315078714176298774463034949664521129235960760161441154674824546838095852097783027016547713600773097867497963042565909146378966112593730472838947329659357915809798089594103687931590058853372161079835461606724799269097456502588868545943443124760981084292580455133430446556587411076934006756356688887306166109049125072508858851388237826837705899873856742361739724299058114351581950735958396371196298669606832409086069093306695574012238374613301814675019158924209820335744326311006284696320400541509629053256887004141523139016219891603943952147867006253842095124498623922869927558895553903559806968366543515579846679740634186015720613771759205015304034020434347027390517790768018556168889689146350136856735008304277146757448832339149403138807451620986726920376458270222491460978511983358206329801684994667241155287640454279529338591231509040737958916708575221863389814103211526986813290795167131561949781398820788046769588359236450865136023128915064363092287711611465196348347825392832907944121475172235025863615624032105733713268377691533651639824727518701726458057530692160244157871807828278437077939450098494028342901907100951957771537940937634840700083963570578487843139421714782998212510584051500929026187639438870579457147036979226037823903732324193814618604626414083874623887140257168141917053831735793921050869609987330654679781997883677196896964132017880592326543928423902829163156041538871094475523040376148857174092460992505456850844089035751110208504239748202326399191755740025807433041459856372507593928970809038326318956739924540829031141429025452065172129285637538752038362411937461911037688991326192837368752314145516210439056669261456939572193000571391750151833469316634152)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [736405743599962438816226163330165451659347252414423726,3733781910583005487027845079727,88860828336,4100197654363700845708936618758,736405743599962436822302950882694207074561080251818927,28162495493079219311849486369093673574597506710881429135574187274300466121,89525048853258387147826170415445223402498011177936,8344701702624629753694701064969674766825396505163955292044457256694050059697396750307963235116031]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9420389568881849943779622838984890310833638598375648195242202662856612293393182484272004536559355379906987380664972390095156092513974821348307468927117686935415902338846348705226122231940883921815040610997479003532806114153052441430589450247946057137415161936870898002361796953884354884101098094059477796615417311207806980207913360765697851855119551212966059233760749550009606763916641035244754944473734837863221193289797031605249995669109936908362943837167101539269175658227703929612705513805670363131274694044393112831278805746321028890822017957830776012324359685026920696799345082893593467830442657552820376396122110172714978166073119473941059415917659823810160845830803871269811019169478422859268377216574992411074922885661168731442378698635084227818779632117664914302006857012561546723552079146023193723727746489353559339402052498364351816044682303594412543185866848593946160231717765792165877427546441235857571782732601624615038193919237781984380695739401701849236830768094676092494367034448351878108416656061345414520226810914801767661822006434169988824907191913355749562438091334897647577818447770187208333180077392271667230114389127484585071710270914418031359214186648364909157815117386153423642643054026660607228937745184676602175557759346650595572268780541347360972565479681566970184727520129498130235039612004372376551177616476176749409195735001466548808071870938348326907105963678098937462699556327529157312750537776641064515683212481392039094063203990356902807603530281265361035875488472347008260295787151273454038358632523933245605801340956647172061517749888034343127527327900422604457424480062926552276312154749685032514893459168535961651145402553583330716275520969508947033982235979067549478057210776623386104515786087300076050153436059149961523044660233588389646911367682965981125923461587686233167247969669051819507073348787067012555465124731636999492135230330765900402593871615473255392547609685149663402217138505278342666531710005172142927979788668505193887025973014351076680338698821425924659944349873456800470043341561732551718997070218825576967296295320728275823787985364638301826323275935102154424527432780408016956589512944902973318331901627709082466204266068286603759549181042926445591960544033404347481209247101223186410314528221164101987053574323786157149929332331121416882023286258427051633384140233937292058434955918438209726463147599824715635661329837717358873340305851545385239039435475301417471921990370498459032845693336746714292479231260896532185347604566473137985063890990398372966304666698767427102974677288594108751545643649853708122650979094818941414062279733092750130696471613197688869288765057419879336061880214755373158074885556097727855700469484851140118587046944436345635282204222331354764271699331767038674720)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4594166460014339243,2476109802076023400420111656109,86178112805,24502240312974299003035039470789926,27747505077725803496247984981845287,162848117824794353362223095037948241192,205376111140952781382079254139010950448,85080409565421719069190764119618364723,275159607235239617200023450577058014519,9024100084839738404306875798066760835349874264607888418181,25962752021863400147132925538182594,92450951861869067863693947506340921586769001358787,137757770255273419071942044538824671799472354141649,49215616530487905418303910279679348421519767186177483213284842,208898830767929940446939436351922125018563114402211251610753043281346877515917264319587839]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 78479836264325699853951252871850057051886101037082508623481709426387204793086950406194133658765245189330089500973589084074119584660347146085623528799278340955026756071047567377173751298465186774931757513237948211642398490151285535781255467019744213037732749677720315647426771420563678471009376838546752250200344021295870905961479546012324642329380057509569950999658471964236192678279089468704695944504535690509505012050255091083195564873532676436182454549187626230139916831859009030129682883921826540565551962608515672593217492675823105127264953518118931500053827561068887125177190520306024567847277249826904857610550097657029687353859859038817746521099882872182357380906599863674838074532311514299401133948289801815254850631105841797292454850260736707767724281192311158535190887629438251644794894283352754916378532077098704181916595101032132519302461050453541485540341497755618943880220332822679377109860609117190297910523164496341226981721365608623872692757738620697102857396594339497382928249848487977838060410335572565305280225186127560198806164158885034847351785741427882782758454015789514564807093494225669187470428197580526370884878826955605133303920867282173411125747775848112983692632173514539858874017218230649337144656130171874614673548909101009416283608811205208340588218811394343251296381110312895949523432177789734242322966182599778516147248202107511724947626231137233172719946166732855920479000578395466481329126905913797650566717304664772282146898805727577766551518354076967404631020763266212335312897243258139683156513469565053737193817690219265305171264391169143420520841460333652718775268263840528990863056204463757435634231618953970443666786284382928102597228725976209610238006537714070427659550032504584892139040330668229831356001435700983532422989199113557681860920871052957523879170710914747901480544760284627681164885252573336436206969758096941107865685352000599448066421239214453599198456838304887587409247655607386707398529472206125522599588657262592191225281675586907091491551049633563292503320347913566278770242501725248423841466532666817611970065429233932182472187308081194001740681783499739165316361954081224973126263124088710487528059664072784871796330619332830026517224027069581447868818060468197348864898564800959014346393663407411304365427801085874799172884170430684602731979914595887809539274335345395439253134287867232050124186766796804880872787392328489824869547818904179691905175186797377149212043521651093962664017445096485666008691995692379812432378718922885972069609516585196210276332542949358701525690348419477736713361584104271004562973200203794240449636111398176660845386879982013602209762009545416986972932477051797487466300622908085340580659695006770633620849607668984327623753631840435766700795581756267926418697486865512)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [102284240399,4110115682525797128192438838832,297427483448143740028954230,10973300689458287310881837036020593531268015881,102284437258,4594091650541365004,25151356629111296455078831629248269,25152713539559085437913798896756501,556418653628182,4540037459091040024,170161873994442465294372205366151096124,116243081180,204721639575898661167522035946795476959,10973300689458286885007493931277101011649865696,421300394028667857275735189724420652077224019387296095989306664959]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2500151446475243007695059378236089512955146277246418337197298035440618096753260505945759719895750239481047686282996595595837540920129908560966052554127133725328801448719942391391030425851711391611841791234204514437803313892761644599940457916411619297100271486343976278949201294461425917584189049884274052063957568759111743201798699204708403116317992131013847333835293408708593867444106776009399063178381809926314682681356552442534029091712741774780652741382611980092720515653189466984120606855805663073989639581467085887087991347258986940578879494914797251598192128493693115409249172200617814092499312350981693732732761153124794939984094180360703911581360827497162168182197269321243682824871584605865395565081399081302448287016655729428760643348792077120351775933691599415446397723625263470949235797522579347932137273742607127884162476753258418637517065030627995298868512409174413169787918464534285138784779162175866281271635138288279734911162808913446866211654807260689911724494153488124653584799173232910785431336286551581175276248915604780878783187032309615261609235660637056611227811907556197642766437318917102293241339556024163461620534738636821221220835565366041264510568423345590170420662391972884857398860820357751747012189714564250349572278498437935881011719975768778902182556498191976706961319300933696977002819380254610273411468983169309025332962023584469408730048784775375781200912789519715095053402758744895652641271538196447660033920025171414583401587348333495712204278048120169026238157161390826726688167087371686416318906998810409665398701415449349540398395289904817850642616126804212895478489153133423265128963816007918059774362097245879872287395048434644290464860174200351502454543938673932177023163093577924450499798084907033924293375910082891563573874285196043541928884727670243351781585140894403232681070720112479143488268043748590529405750387862236646913876597606608745695077270347860105491561160758939358469938578361808167470823207201746877775168965935847794792434365490095265060739184822768737558056527015295610030840893933773063653207832693358338006493973070553107028624589360701705208585812436754155959654006310344531650148908661052515888511457627189988988116573377473563194142689008904604662662908486845541899182567533916433763731870420882393388761031435565014284868020399268349011618364122337920772722918083145952697013223981634420216008617291703727725803642286658504496332561880400935506036995283628163475775056094082575607529074846682878475514966654650934314422719052610909481271765389519158553656316633829278906519403019449255014700040790848050978188047788826039493764446303213413587341733428594776684928719626879878198186071578086546611584300293447230423408947210911829305277883277631362038669255378959334563410604312534344940347523129881283549962998711490074950241660)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [25476934987603656580894705579698230,108189165661,25477232093217512236695176133126243,3350953017046640854,114097170649,19878920632903268388761262957701344,149812393067934484545755346517851862398563823560951,3783299521305122776650426034425,19959772941322316965993508047923453,3783299521305122741461758978303,3050387024349290319090063157504,18287661981695822283105577121369513093571717385,25476618072538994457226647624919311,297430878405752606573144337,2436525944407211570102243272979,313128464884406376725227796,30993433484731068329155527873440027,3477198975971043612,1881891328335399011481569405215,1881891329073827319744087927076,2505820363165887938671947786536,114096777513,302259497341767508787407146,2436495720376259463440117639467,84413118002228051727808036518541371697,114094942514,2476109800747713465601858873655,39109007160439287982392,8600633083084024581014113005087033,297422907880871151735384385,3179184782133857213492353771842,393664624535875,28042365964654776920389,4288366958481865786329352317255,642530212165224627797439172829179458300234,265991427100934532141820236,102284044621,115170388302,26566410312165588838735,8600761843356843481542505494292817,313125069476415562310035794,108808341820198209905568083,308310620360366529175759191,3070196483567473486485089397080,170161874024153026237221331964535843162,459410703171527897864087900,459410703171552091414866270,459410703171527889273858400,3050406367162404153156858980706,86177917284,4594197249559832933,107114834278,24502270023535241852161637049772392,24339961226686310250395827816442217,113023101290,135204155827133928973630319557056680825087407499628,85080734004733915321735863648983722351,102285617523,2535573237251068091348810639733,56497220452723183958112934563301730678,3109854085711353904159242660215,23205196053572945155724280219904376,642515589602803595958675721652855070468476,3387117599499919468162947459453,1361285002775744161299145484231708443781502,4594091680337701247,664302963572076130396118206641637491353984,2436495720376259463441191381377,111947721090,18421466452886518600320529814019326395179510176,419653081469803609499228773411314517499552182586562436991508457909,4575940928966797750,403192410755164298783545029581103462657019663912015367887182244283,24989077542822864854470062236412349,28884409429364483121375309746055615,308312391536045576582015424,307100218765186205999901121,29518267666326742804931,15543241086360330599293765714148465462555495870662386144281602798274219948569171241437,51428197186687191495347937052439565774249166946087299104287214,19064335872357899416855640181371496626276448756892854233687967039920629579115331496446,30505942512520507732460186426419711]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 329979937607036282158282348098668950562603202285974001310105401151807267738799802212451552149125698952880475570201437389002906603003306385058257139963920569207220121321702944408013101942787884015075834029471464331829042912518805713991745493162841613633295538867480693638712751149434770296114032604976286177738845319541128215423085304109769334753472075046091873283258133171591998955131768076403048659846197232299822343611326107431979733554853661170416625005195225731248308315623391252949472178380258197189921801576967636826268075103722043540363652060044671245818732569401273166153932730196837603380487350451631561423315595314629689937567387728950784674626825650762652362501923093234444342112214994574992162208947876995558310181581836393248432955690333359427377319229033705971625053513646217860155021667413941331148465730689737736112918346237612678650637585434978178748652779781066591145967468539894757767902434954960875928282841763689682432901898218861820936000251961229790045625039960271154997383401394257884471958331037894556911410267842820557050599360151292190745449200235574873447891722529873691975020669129308514962667002794290019105387554412354349697714509961031514671997448929476841576755171271444542374044611264959943989427827914507316029680409321411788706329284174611596176836389729189209716302736604150316488093105618940592369838458774376877205176521354906219291531839356368751165158763849170348229380800671011547988670359805562653090031167584423541374657034573087077304275312831986658019044287426724012147696975709323972951721317227717717541920728049852010571928165806442161589478505997923714786004492537410381990825705456038453849973681823185895992853148579446936361712117256823640173128299983172360929630414397937893390001731199810334153778523442358862182291185429696314684489974350202852113861857130864617538178952666842917235936528831346091832463635700897502842659560287794305733981049695093926062621366421877065326726832296601634456471434011452851047025601532310928193412180042604646173601550162595208388467251225633037078196611418852119055875967816140036267903728153997298984100957551894547821800645597598784319833987450796990202018788838247509452500547322298971756415640146816176721808118591138046821007081269367869814528032735312047116946552419887623162478857593617397014553576886583732583241890322023873984138464282020551023324532884281603023232925081216439776912664880263810389578658652081180049366843423541370323980634961041065840939415032468232132874004835263474626609043770823200570787311479547963020557287930928508234684268578254765215840013836019468902252754023785151129686436408045175393809538571559036367403410513089523361829610545786744809942104624693758169372549691747931435205234179673681605189755883383199370401168810930399367661568289919143070290839349968745534467165929953455568431688660523104027294543065819865906660626742767555126277127827310534245783351839123204590476596739861002189452944919768977058222923447869860498300122085695293515399948801437557804676809902578820444034004053348604327736114448174166229805907353495243262546164408560192537094687332238845)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [25476618036262660111165412687456874,2525695109101813856376252476023,11419293827322010605523841900147991065182087801,170161873954822339850827792395515406975,3119751561396466806824579050112,20771713123201273769947311000169092,4053716906638191237,2525695111463248951900774836872,190100293683600364851111315795809741450,1393966071437904609267349888834054372469393,20771713129250330969517005964520084,20771713129250773691374776335936152,1393966071437904593549247964258858303400607,11285511057762693044804986925789393319879715493,733402722753714143862466046749513234449224248612793052,78432646458880715076033638846721895135,904026463938826826590348542637734860861516634381298404,33207742636835680070374,305892768721132872779901683,6008035104798738716551437317928833682314513236565027105668,3451284598953965160131929146864911444741008822968206607737473667083166,2323778147174083254661758295884304192796798256329609249956596436170909315141755475855308619696426947363067717210795591680765234752511]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2459276608046764929799951989677239140143440691049176954128131852152931698892541223960959049558011776095280813392987808476384451373206235966480021343327627637854515652728748336065513269198421116661516687633316173550040164127532706447226854040207865414125087810136327301068859663304190205682030332088548231815600049495236168747689059646817184398644864828173518065149566539483015790998555437546728881932403741476442060299396586246557843171285825984980879285400707750372471816172971370783713282708291607316384218709537399726937536448617439773276253441442020714126853546316914348538161583703894054175787902389173296499174640928453616129767497550756717137989842883467181562754428539226599660755024188160797336324096328073222025954182842871303235235835414472891541931355242426587250856267537847421452713978919894633009371078940328696896079157857432129526857703440607967423957448294141868403329009062546572299050581384723484541164901005906843571992309161323810307217973471112504217217449686085841997017500328179759174792163363325902810784223879316093799868936231879082354018504626680801667330082253733787224172408447752726360907444562662952530619171100651589230991958405320314796754900744632327255622322834540562976777169897016344766204168381890497972662108645845098781098883422741470629459381488436343293111006315432293998336508611548664962695646685098169094446812957694554324684049234798676558645201345985100049927382057388725076033510587057025164905220658953631446538263304086697470974713034870163210483132618992054608614121817842454180015925731802725112222282080322581306014234555952846074040985690086725820473691749216696941983898563348118630250757191910547970597964031149527964569073594033378289536754320864224107879585153235424847826403123429112306369393503490401662127236909737345958920565949505678671114336117206229546890775633854563447835302901712649969563289484095066972875529985776668158427815420205478003503656574700177396282378650541631838681521184715789261732716201736671991170232887547033928082732766895288088519098049434739585019807241006162909951091778933636143362755714345946162456576611402961964325386118590268172533924360332342256693115306061259552066818651641424397512141288683562113730537351828837176024054928324904930654335499144126384862866315370485988202905801632671920748663770661899485953969608457152687981535160549366657065665094109951283489387054107496433085058949217324721945768292542225684319105025719716549224512615373370997206008012951275887427065458535123724695166061657654376099039631679084576253785559706400617300018435823996673035042618958192303280621135948099165987644859411610213738040606713728978407136469022228361660383840580124512247324924898878846671971960257718058279110594649914232527099018100926493798309747992281292047451414609274194409031021)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [163514922629937977029172554263160400969,89526699554870824670630592953329628673796482706507,27585315141253940307407638193155154,20284846099372637051291845802962003,89526699554901401620666792675811084935329209560327,4522025277860916491,19960169089388443691848181800873231,1393964742534427373173167217498737822543121,296221657438239394580540690,51428270740486842351680002423391612552267563007062326234590507,299847991904976554378931500,25962752021863695222973909487758638,27585275527174011430884148840639791,3440877671008906548,3793203037191682791817545264437,302259202013680962824383799,25962752060549764298605005357624632,2476109802223759500195002756412,113277929338022908812024056171721091163050648087871,696978715322273208258412699375977609833792,46773628239753619989043458146156486531266333027662,25962752060549764298616001279208783,57850286539813209779536,3179184781838709303914417499473,696981374102832854185859927442766586457428,309520579395704286870809970,4558164037853523315,25962752060549764298607202233396597,27747505077726246326192145067978102,15416364615533355892062609932004730,2565253571358393237405417876861,272502124987514570634266953187492834689,30830530399284500837729454212951426,2476113429001218344082526875012,3763571070004524796694849006981,42185199317174211061980800560624610937387169163604707438668506826762235315,302259201455140027139861943,85080896432399607639446655659763576249,19879138520030887250428937243372987,69064293539572116587848361849604149212712533667261,16950243347468194115653557255138048141103115712,152007945772857442984475133914417482723233639607754,2535592586705766489045004103116,4053725705953750477,56965455423790133947854,9087004830548429895833728833826258,3050406367162458202950262500819,3783299521305176830842949807572,25962752021863695313052503131991509,3070273862641348312204681227734,158196387578636864997517566537238752731,3723985993964926174641589595612,30019224103154753232419264168439262,101211352543,3367348040441701879318389075426,302259201454988289433873891,3109852876785534289526578064869,78660087270,113023036903,2535592580064145889987690704361,111948770794,2476107384224384177759634009579,113022512620,16815458861065705349108223685051515636670180857,696981374102832885623687071989062169439742,2535534550296422621934278127103]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 101629830320139448971900268731885566465162220032831451679945845924823190754224729380206985436283376216241857926188207505571754081995848332483548099199153027023793617051760339281266816352172831123695735258115992648361724258945625161068978327675074468019882530338777063589614536410062180963369561690631038368596014373388393619214769108553501045485869672889094176505362010545729440076856871703125371870559139966116370593864431187694865132643075465059934803652221402487106682630425475106052755461070664775722243596105726547768092259061392082067391214045032729319084053469365095353914295382013569603616935761780748734809217892338995931311547035381813214889134028059848507837966506357457956516910617883942688103340759784833582267343438377165906756040797588522673738508945874408681724456659780874454370546844380855733163630275526415053367471579353658496432305923422270841719998653068728175114662112477735430834164900895708576311957625184122148878479557970396047660750945748932974591401186327613511099588111576690878141332186504417381631973951147146548025300975795476897018554836065268187601301426558030963769346642384124885628634633800607863326882419208030266390256892253220404971054603256846443680139332754078631365577796166405229162277271827884193290877013709176581667506754999649717667798012666922690227136743299951406181681295044161786401256811415873858462420957892461839139056239053171458930536370145373048266546358950386202987079489058810385033494140559696189442526041014625851890993045694230950944937434132348461348450810768769491196106412840324022715361705123412035905117462776906713264767527611018480262744629094977679701594348902151532340158916281435073489720177768571212559688748554047397901994657599164625558723034247716558356962574641587618382652252444533842795146232020855768294931473485384001416156195559678357795268585658083870364305449555843022678725857737974374102121049965857000083071520567105506933746397920885579937027053235957015032629286696723308480564180593427973109838841331889726283879207141616002703914585804721677648282035724216289369342017227289396910670777501736097159481465709157267073427469652698661839437356792008466946847434404682308463618164756332778713807642852129360133557215829904411508087770243301614721825787195900066792717620346585932479503566399984550079122195074172776001512900911734930727279043594324487496968520715981273902641608990520154550683981155535774311531892530677478474049898499272016196677676883360097794705302496808163677386030956065584692145992841170567791213309648477200243893270958616104448341354214228157878779767958653901239999944160455953274522781398922035312456253665000172083218817948458937835562104788761721584337143075451961775588000020610412061516819859765680148455293957227318309498055759231784653910134849701091248681581246112865702506454366886255545010945857890285855300546309961337002714673256838603326502335649293044532238300549729258873890016822899915385758530532452508725077532170420762189505125523257987446694568674203485894940099889529452381957)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2535592580064073812629827595776,3763492480381408725488492260865,1137515968105344382965258112406519603320772107127139842,374779844185467209630330371,3763492480381246578309720878597,25151356648454109460826506562874886,1099418915043443793822948601351,9006469462597277129992961671114250,305886716783746862508912142,25962128096456822802563098969943568,115708243473,609856457908538350852340871352281628945940,3783433726238307566280238640662,25475964356764069755843485191024151,2535607094258377719380438396441,1377623212498443083619662410347797689052703,35569520432581857259041,4630195248981487138,120899075936034176599928356,120899075990083970003447333,5709682305685904842409565089494804263347334696,4594091676043062825,2535592586705838553247386480175,139584334781162761569441243582037922273347036458550,609138569195064,101554786866472840134733369,3369077396246769210,249915715436162456119728357614498360897,30992789678531565876379086517939779,302259497341694941020892741,10053940078532716663850513610935972160838142896625168330372,2476109800747299281779021229702,2535573237251068093545686412935,2387020432536822460557791506056,2525669716936785051348640902798,229723062631014259792522897,2525689059749898885415436725907,2387020432536786422964679519894,296213834487299533763686043,296218705652901045485645471,309522645683393883877093024,309522645683393888172060321,309522645593306498166894242,309522645683393888173108899,296219591114641980392681124,296221952586148972516814501,296221952586148980033007270,296221067124408040832577191,296221952586148980034055848,296219591096616583544123049,296221952568123578891054762,296219591114641980391108267,296213982061256522023677612,296213982061120182581833389,2426650235436987325025839525551,19879148393324662004285848678018736,296213982061256522560679601,308304569161698425573060276,76737299717314157520674648554771222127812265947053440881372883,162847468559901236233780646993618185949,296221952477990005100457694,2426642981883150694699031015147,1911606726310196729210108227308,168831834603223692659173600931691605900,2476113429001218337484919386023,10928671971153094375212323421246323293496717264,309517775202462680950517713,309517479982376745077551058,3675253993133486049,2476106172789248817174085808102,20771574463031819010408756453748712,625343159807578539117605126976737885744392951519386472045977677816,9367334166738420745507463590862066674464782349742697590783]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 429173769981926006985182239896819809355458475432233833909429669528127469206428650568408634170199353962566663184614713516038913715882922900838837887897003795291290976349207640847391636564233994336806663325130472140005988755377639169025314524561819751567095767235209888220230360134283587568595368436315327838205458955831918152160216850696156790962255065683435902946051706718249223238148814850644175356946477915926019001980741444356485968406057551045405216187970864703890942444631055890149522884073925571130339314656975196448562386157380971293426479500923274137391952182179468987884275838210642774133251383809271020850194447627645073486544410033198182238396224448853789948610971489315174231352844622203552656966744990117483649621496388847618506027367711695956845962268003106371409830108902244499772156489959126363018664678789280789768260627204400775570178450839953819452921579988862749821601997839553030115018565804573159182692533409462609013878484822716286128283222331968086643517407191562750509265333638197618676685880504497358386475051256221051799735646831020868300290131842793851849032016127656589354891186391773218730914740067749487429573357270744364652717418149293236735473708265340760896890800580810567069040692017841701189929313123599643045753714259891239180400466336903952515119054052613465730575276680776376610918573350718719971342602894715381992912548046051754090398356255136365857251978590645897899402726985028836565097241453712415713439610493211803857866675763986251697432412052323380235307565682544097410501742062461719640434289575518976765482041632343496187614198608724739777605574820062958005359773121054208701436724757078841023604645097199422345854222342975706890312755010589689819805436474162270508672496663765794744376077785354326005345939073106423500430323205587571945763215541181974537726723666174126938495231850794054639885085609302604183130649899318030063539200145259207115310678512431653434156337360595175912313054327620948145539411640766524535724527547884046961812235717692601004730379817502471914252484507962316621484619890356157767772601437181650542733157883291108075076273199111358502329224307526480965332204547172978150925872159989412254413614710335200444486912639021482005603573925146832020403736825179360614507844792403728678502306806647836116196139889168057219377543054763538677623109418205392677582727802687594792400589668508107472186859763642027233697393913809766314467608090143709550453070566145487888296873689665010272037655634795455129844303396067046426457751066019990801179220235139631137243284325224742030479459598030341105255740567220256381255853023804695439159223769424355993626616201925250818606924817310549303507705494890326608799359693093002933269727867233536225694907631407023375101865438840115495595217144505534744380506400353931271013056609318291458787821236613327997410909984100397732744499202129222368435836404347946270866816581049075533434150660744389839028012018164740691670533200340781423988255199425336451566097396425293050399608567155941364822784084743220804978312)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [85080896392779479539679114294409539584,302259202175810550217945266,309520579305700488205840567,4341982467162583232,2720497454436790466,930964861716930720564104907504117656496488217524842698,20771574467876229206003297687875790,160191365525838453668683377124073615569,11419293828651806142326854143336187789579137238,2386996253282308170458212511960,169496124072522344049376725302693572832,309520579431865049446625506,3723874771756449871246980296932,11419370053896082270756466032342572712672014568,85080409565427763549958279939491344619,2525669716936785051346493419756,296221952568123579696361710,229719520333741153487630577,4161768112786190578,766340952314030940571240039205911146868986024761471220,6008080009802902454097607710500930389798753794011667607805,296221952586137968808505644,2426642981144199887496009986350,309518217924302857793483060,2525689059749862854419394507069,162849983885731439272450418179651056095,3783299521305122776637540643298,139582015476439524382179868482713238517459620770277,168831834444748022603723723628125827559,75533690018406225166565107064572954169331372915337032785113581,150546087851787397230952756506437988884651192103411,2525669716936749020352598684148,1911606726310358863199840776693,296211916025915867970318845,2179031998088632929146396094975]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4172207343863926862387331751835078595653245211551896554142476071647098488113102863744972167433126655530708346314046264834920604895615821547852432834140138120430362174309191486814682659693544093569523668271372353553825020937110732461598741879208475197347631403551121233571928460551289648003298770162247462002511267434659852661782682688507181525622917495720858547463925215194339339321205186154361705860708650221257555944372650220734144261867596610784467576424666305563770639021442506533769538305281677084139916302245253855376966191140381386806673772021480967314391096200135743769086190237540507539530459775462523169534312310319617271564720423357882799130905294743277156939454110953783020467043273055718252115070369194760200132149055109288963917669155607079896205916847604562097251694673324746290584010691529285533847718454047176134485110660407740004472247360608766583599309154074013000402684378788395166199941940916715289719534556700707156463832912004617260550296777041048177923609528983423320702686399026044750230292538996643782135107374814276451529416994489241413834061306996679737442086934026168035818632573651678647483716852559929358345215876402664999670523044011695896785628001417106528035454900781245915072699539721101780146424516044203205219133061056152982810685272921107161410674013035113013240132910987459292596485122008191082321995035008833735518048271382220474142048917952324098398149449822597658748144690700859273139469777903092547620233066192409207552841027516884719539596064812036062888721115575713499262697780121288882989001758092939083084377163445208088993505555765537004873798761400662132959454328544157895708830315689396963047149744215513944825655777572803069243349632357536538048143002020586578209307192442036250772499358837193545576556112131489036710820218249814279702920051724021253851069778441588295634240991869881004889974432083836010278345599511396435991282410644096748429725269938514923006754117667785181616502785845218731679636112184804049803172307542384257612594778119843663651833629664077077828358073529685831658231912978350229493753693681673293924990153525147874711044282241567497677146339540034471198895719119019026099850038499504534993866360930719719409350861577409177272049084837829114317126199861642307247625335921202227294304537524929816502427541360406682457127909599874164482928556062307758181406441963848837010922336815497031465731732434391620011020508524765931695832796365296825006947912515281671598010952487783551513165591832310170609738903566171597266128017679013566601277814608834632777346418276175539053156402370321275261269670641542770740921963852945090572765481718924416880916319115429172214732950727362829987439879858849354054450044077680834671286357522697384912107059061315337034204647702553564819178244316642550351911971892769366044769120755733477664762439891884182528385667980177120583028033641621788141785312136283979144418656504158473208250964339715323474233478)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2179001770810963789104957764096,1125539690530392902591304071261182890292282040994411014,19878920632903268460836451329421884,296214868171616978472743486,296214868171616982767710784,538787543921218,3981454775251776068,3909566506004525637,3909566503320171079,296218705562802651772170824,2535567196016494986795332612683,310712679785004512639496784,24795396734090349032019,24795396734103234196054,4522139652303303255,4522139643713368664,3441027209422123610,4017487967631127133,309521907723508356820709982,4305718348078330465,4305896475406316131,4305718350764520038,4017487970317316713,4017487970315481708,1822462948319612202672417616496,4629977519638983283,4629977527156224630,309513052259448694551622263,309513052259448690256654968,309513052187373504032682617,309521907723543541192798842,302267614809956843824034428,393664624669309,3441027207812297344,3441027207811510915,3441027209423041156,551988661924486,3440890868369666697,3440890868370190987,3440877673156915854,3441027207812035217,4233759698275742354,2535528505666171383164832264852,302259497161586142177211029,228505427822304283287532186,228505427822291087000515231,285334240503047353600979616,309521169727644618872271521,309521907723543549782733474,296219591114630982051508899,268409573888082164520530596,309517775202462693835420325,2900529283439997608,3441027206738293418,3441027204590285485,3440890865148441264,3080589700819727026,3188689286016152245,3188794839132418744,155537607316069944116486389462314463933,3441027209422648000,3188794843964322499,4305718350762685124,35272498801250775020229,287752387290181791840154310,287750321146750349220459207,287752387290181798282605256,229721881805248148834562761,287752387290172995747132106,4305931677227496139,4630226043360195276,4305958048055636685,4305958048057471695,4305958048057799377,4305687561752752852,4305958044297540310,4305896475404481240,4305896471648219866,4305958044299375324,4305861303111987933,288968249842247635700232927,20771554662042018423106774143873760,4305896475406643938,4305896471646384868,288967806904016967266972391,4305953672291431144,194659490793035626886116075,309517775202445088764474092,309520136601859309996356333,309520136673969689182352110,309517479982482315373720303,24795432762887904932594,24795432762900789834485,170160331798357776193913308014047146744,30845982844473566049018,223676071791196132978897661,296221952586076396157350654,296221067034274467041981183,296221952586137977398440704,4630107279459365633,3405128180814590722,3405110588628546307,2900637035579519749,3441165773926576902,2900458905568949001,3333052994590618378,2900529283439932173,2900529274313126672,2900637044170568466,2900654636356612884,3981536151189992213,4017696894975226646,4017688098882204439,4017564950893376280,4630107283754332953,3405128185109558042,3441165778221544219,3188794843964257053,3188920188289823519,3188920201174725409,3188867411731690275,3188867424616592165,4269801719767380774,3188924607005864743,3188920201175380777,3188867424617247531,4630212836872172332,4305962459794518829,29517979400753062621999,3405097392878203696,2792555040958526258,32173914026069122265910,2792359320372523833,4017564951967118138,2792555033442267964,230923574609438721526707009,3909566506004591427,3765451322224030533,3621327334833533766,3693393751002723143,4197796886451729225,3693384928871461707,269622632606906276981486414,296219591006518189830648655,19311171596151813776082063695721298,286549955228785302863786837,3711282790689387350,2594383459724997464,285334240503034159461446489,285334240394947768404554586,285334240503047360043430747,309521907561374371651924828,2535586532924921348221964858208,309520136673969680592417633,309520136673916904034284386,309519841453954130643530595,287759176700890805498819428,296221657438166818221077349,286549955228785299640726376,268405146561409287078228841,296214868063504199136785259,296219591114630969166607212,227304030166014491901703021,228505427822304283288056690,3404862071350637429,3404862067592541048,3404994014356583291,3404994012745970558,3404994008987874177,228505427714204695943623558,3404862071351161737,3404848873453007756,3404994014357566351,3404994012746494866,223676071791196135663252373,27303361114261061022617,4630116081994838938,3675377153470018459,262366420385347144805692318,538793986896800,538793986372514,4630239241257759651,4630239228372857764,249914741236776287631330993246945686437,4414013669700940710,262366420385347147490112425,262366420385347147490046892,3909335605878338479,3909460952888325041,310712384565024142766683062,230923574609429923286201275,4269685155697144765,4629973125887439808,4629977527156749251,4629946733313405894,4629977523934999497,4629977523933950924,538787543921614,162849659367177780845705620635589981138,265991427100947728428839891,265995560072432523821069268,3440890867295925206,3440890867296449497,3441027209422910426,3440868874915886045,3440890868370453471,3440877673156391906,4630120480041350115,3441156979443839972,3441027206737769446,551988664087528,551988125053930,4522135245129921515,4630252431639262188,552017921389549,552017923617774,3981454775249941488,3981632903649833970,3693261768534930420,3693270590666191861,265991427100947726281356278,2792555040958460919,2756530665876763640,3981393199377560570,3981454772028716029,3981632892912415743]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 379487509660480918498670610487977474976912242962499902852113927167658216239204921133817415798066178091095878714146536541281014220699000431458837680386796799751743624459994130903499748101083819099015928251265271592092069517834576160300274382153126223386479553324508840063075489104268547168461944611121722269130431749080839814214118033943762461954105452898633322630729382887857015560113409604992834977472049120023234044605650229257122225881178848190972517616776864944544669611429753078062229352356317620501251260277692103384147053273332033376483225499698178972842602354414284632432486400349633130638525157073725640354335815685315018989075187102922668227027905535200492116949365158599727030009353902413742004659240490372996645553524681763419103842839488700293637209151984945086657538127516607571300204881826595908571068449543121614322928816637973900411627900920718153515983712785726140181134437436917131773128676056634739562418060971429255232910801895529401581315558656954679225822220622400724027917175889245059424441996949076360565775843005047197654623974314389130809495944736372676942370261544878265749108965581235398123561552998136798582034001275277600788701030729310447586299542366194178318526917159870483752121724911452582559284065031504288983182818466088851091394310980217546192656619275476446002995287511551335314960457819006481538760150300218364779671932398927858750228769821448617600382261325135522083233875838404460500995164078385692887701167245387437423547773642092023179183127397366067699297893225930883993838190358549428049337752166424858862457889387271261911666170744000737066023196963282222580035176233397816285813976809533556217820788493987150165142367763896421926401416924921084047156251092156412157696903708168309691985101439244951988913394696571203810274841155014513772075467757191698968008359246668962913490035392209819838232681262854022693917976500645900150496332194055113646500328053653957443877224298952378782483885736725405770582867335490289072149855501480437098112979591974524179472835512453582786210035197336133626786494222004537064126724873642116167476563577231939824660212105384621918357361139184177052658329287970195725797918191669729939661255928905724313113733650040563649590476693257465484026200090417454816669845825577220659556893804578492369204267235137294168525665258960259489242281139832722046403449696649807096792444320376933090777615403680618126132009359871919341108079097435354572534786672803758217932894929301093578859705704496223247029341864134099833107646707055100046426698309266692399501151645107066049598971352366738601896630824195816543930120989456238824740783319018276061676795106826801197839707899398954601020080390582502909946252717867354019611406610771253496290141027464938194657919935867242410058901428269045871816478250351428495020391643397959366399701065823842371788077125630415021901433738472618912955396914216968347063181377880920369569975158006273851675890249417517733507099030477353577257965408470616064500330866799361984288897761868880003277209906610263877353253699914274856735102344631892532422643518311791691973555911872602846926136860005851669996919497388289884516141462660238110077022296751128934424813122041018124087750899922401569448750484106033120901773737763579902974562647038412669795273362686599418779556636927674906064158492780562479074919374950067370224213179995427467878885824686982699123051712109584594083379144165739715374648934543848378356725058308697612609085723187722555426886446757853017755400535466130847320468787371144103551898186484940202003436170474167458466114861382010382879618394254754795151210649004600296370632132855056185049486946512234238495526820815915538324390909)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2684468656880890881,4233759698275677187,4233759695054451717,4305817321573135366,34535385691398438564873,34535385691401659855884,2720497445846856718,2720497454437577744,3008628865952592915,3333000191993918485,3333035376366007318,3044800599483167768,22286315170952791143449,3621331733416981530,499205662716956,3729418124473873438,4197601170697630753,4197796886451794978,4414048862662964259,4269898481625084964,4630221644776748069,3981632903652062247,4017696907860128808,3981632896133641258,3981641709677196331,3981632896135476269,3981632903651669039,4017421996933461042,4017666091199181876,4017666099254080566,4017666099252245560,4017666099254408250,4017564948745892923,4017666091201016893,310712679712929322119509058,310712679785004508343481415,4629977527155176522,4629973121592472652,4629973125888488527,3711282790689911888,2756535063924126801,2756535038958842963,3765464516363564117,3765460118317053015,3765464525222458456,3765460127175947353,4269872090124399706,252695900209068110098510939,252695900209068110097986652,4305962468384453725,4197726517707617375,4197726517707551841,3044800612368331875,281709233787411592048194662,309512757039468324679857255,309513052259431098070611048,229723652944902799149249641,3711405951026443370,3711405951025919083,2720363305428268142,4305878894226125935,4269658764196852850,3404994014357107829,4269929247278511223,516831403259000,516831403193465,4269929250499736699,4269929250501964925,4269929247280346239,2535581701945684806197514220673,2612397857966011523,2612402256549459077,3729299388222092422,3729299388222616711,4269863279802070153,4269863273359619211,4269863276580844685,4269801711714317454,4269788517574784143,4269863279804298385,4269863276582679699,4305808519037662356,3080829420392887445,3333031001673381014,3441117392730272919,296213982061256538398373017,2426514819511100903372652754077,2426592200061327735741700584609,19878643267843548042380563254293670,296214867126663103170688171,30506952683683298844723240940549293,229717601331723192205456561,1881896164923706841170562725045,32911261507815740486839,25476301080086993326602535302837432,538793986897081,32026574447594496013499,166173378096610345881563276518463550653,187405197699265369252541630,25476598186909184560250471853765824,162845845937413918019418371324632577219,208704130068006052082776665404684088517,25476598186909184488190675033961670,538793986897096,11419255707056040893447286419326240565765125322,538793986372812,27303793582970590901455,25152079633250167951996918132880593,296214867847289618401277140,4413800341358884053,2426650225843869741169612371158,1393959423026048163032074684456855734727899,49217823578509440421115975818927125847284998272953259348374822,20771614060192984914554013856314666,296213982061095988761670959,30993413601521029469472809687659825,282921554708838234358560051,4521897732362548532,20771614084372829724762224817354039,170161062569278698723780814959134389564,89526699554870824670630592953034444737621087663423,282921259560937452515374401,1393962747394131666345547475811231301907780,2426514818182701032931899716936,1393959424648799421503587915585846206674252,24795396734090349032782,25476598182064921902456563477427536,18287651050789317766623762421277597601055028561,19878643283560765099738348909999445,190097696554569052744184814922351064407,904026463938810491707183427022628987773834298867791193,403192410755116397335515647859419924216000574182409137278480954714,170161062539571768690461231148835026271,2535530923517522382047029376355,20284836195852322714125053663589734,19878643302902397261685733637961064,2426592200061327700557327971692,2426592200061886281051540501871,29517817290944800503153,2426616373559827324721949193590,20771247579154222137088989876893048,121857428908643594212609301828869510566424685175799040371040924091362303648466865109775779,1881896163742899047671037572519,1862084287411054504755952760235,2535523666421118062492677780911,2535588959040701918089651303859,2720497454437578165,69061662046190184176186545216447507796380006135222,2535585328722621186348775060921,139584334732137505552575893435126570520376560530875,10053940078532716663845193615709628650866034019613759452605,17039136068508309362095286738689093515158959557,3763566225299019015635474986438,51628892706924861161856523400352257824231483608683140931827176,34387469458657462334954,2535588959633159713592530449899,177730839609255547163620845,2535603468068998595945170712053,229723061982438738307528182,1881896164923742905151954236922,227300783124642770018186749,1862087914041696112941385266687]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 7035113875717033069249268195658629111462070894247847095199849511012221134972913595431994052029197511337127947572695292919805613426983511719790291643628425296394138274585112324506974623313568328192431768788863449609995109249199001952180688421112695689513873321531570735316211160426175417766593693847792480106847127167248710433374998053334566369166104505326877974935311979649435549029050942690842956142527060691786373181774579449008004378812599895009129868720883222341216336412945152514741624706368507265698998813041574270277627449248370134348581727999001536888517214835402809018775833699255634084743484606672784813039158370997737394797084152483061405608552690736607276960633165197171740529915082496251609283291623367622218029394749765999823535400888836580601903647247209415432479593819550622798557795154823573735438757305970504383030428655693639147822905384659803534861981118859270851729977543967250100346598645958920111825237135056456428410115459538972714212398587700112112528100644183872914407185000731802552708323600720310137197683676703318501433110196636961509420638950235782501521510883667038509811787014261510119517880600965001820451654729448033300890362548028687180040786766537158372414653214262313332503447504624927244750826063424062399472461802103525104752719999448331583751702588260348354411883917577846873707117346328387929303242602311175583530747085713388812614474779674785701630084025150868910279899123463939601379627095630313037911266176341589016650816589191550380196563063547719920945126248396183425871927620402726556309855375357791553698611066476688103424271632767069340976968173675605472314618438055882278129445459992810213923356372485898001294889078724167962680015385584887786451591565060852193802206993544605427367544640689990643929223635196055938704317971552717894550527293840645937167638277136778503479709557138968556406340002975828847192314569051113138584272807289131253098017220236613132443675102773300713872429433446324292298062796072426962756864784960407030219354231363046519003785061748592689049980605558837424202408486486371234648409043203518013328790250087195027094296214443301467225281750549570604212258613816993480403055137272144374896399439723904239196653610052588087526068387481736107226243001746459372134695614160540781848299356812252702633723144845315243451066259396466589654541273361822933797418620005405786843660416500738230433794223954512264846344975718797896575200602969875449213241236970731495006100939850121794594493543003625644716496563533691280000781259937939585334618265825407022172375814874974533806017345611945490529629716055533856131382711156679331695021196280669663038709191550086170196868990482386396199742023248928848421519928990908168299358517265572675590222464639282838540933473126989910894347737629366590541231232933070946995018755787630023452768563022876042923818913679711547162597809905523902190850124287691182239862598881586407851957759217839001769239298732680768165353349573098523030015065021606251167506294881193657467663820642496299843567101891662400244336349483096441344094615941967923671816486258183529111137855327601451120507137694592282835748673511539728370118225863012509970126609906770080114486525164611591795242540419690330714742135573884890224739178330452284020777950332592778514854486913204928248668320898124937058440247233760025029343722925030359148222300590007535200371173505479498848771982233342)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1862048015355956666083925440001,2476107378319372179825831065093,302259201869515171442865671,309515561250812290309240329,930964861493596565605001497168629137781083881967728138,20771524949057024117163172409030155,158859540529910643021247144022458840588,11419277493765071600002292843221486669621245455,2030448968458081464560428922386,158852969029199059879975741917513627156,1881896163743151249250170320412,296221952477996602170226205,309520136673901510871496222,766339125213677301367821499299696233065379582661080608,6008080002127877659874314394040245325580724735318970578466,29517817290953391617572,137392573159365415312520490496597586887562333533737,1862084280032356804901777847854,139581792447172245314398615415157402949422311945779,162848117884240863132963164430346991159,150546087824524928441186374416051691823435850724920,1862084285049006488624959993404,1125539690128919524875725609377233661498033005483505215,138853584098627533921804837018050107745592688686657,296219591114630951984674370,37045368020694919951939,30992789678531565786320299386189382,25962752079892577376419072032880199,30506893262560675222619929460880970,13738402490751745098019777610935117869944288846,138853584098627533921804837018050107752183316002385,3119722547176363657377157428956,1393952112677739308835643495182450819905268,170160169955019124936543673270366156537,296219591006412620339820282,9220421141535573976390180558896995977214300275434209654530,162848117824743575821540209185196259241,162848117824743575821540209184658634697,10928552191759775866336757858115651167082690512,6008035104799273901761785940795948637738795783389103962085,162848442422601561745570264594790397931,573441646294805614992378529540566580433306368761097329798031021043137220025913515917716489809313691318256,70000200967796455633683333450629181986286590315744028737849599152774098722099593337790774901039773695]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 71849212009406245376956710026112081396100955108229323478613530314329106519673891847791141306101607591307416883765846391273776627114449855736592049599334821289096993733641852481917659993142667763839302890980078056115258017066729116514175617507357820506153289051906783995594879124740535815649756896291697602562118665158890733214098607831732783441875654868323748920585905074029448378985105756180824988230070825437889571388727972113487604344827795295560056028806785596145533340294226748210781075854234167160707668817572662788398307241463451831752858461505622893571492813807261200038205252901645919817751235288615006903366304441297869354301318004037478271920711437792704131550778634055227497270536871166847244625799625082167252577241821324897945900605653904321355021544256175187519888117586559444735079635071417336024780444207040927205590802793552786906084837302712085390180284315182095179217886304498794131942391410539659658455920502854965809147210293338886622780903220365679847675037713039019200576513760045888056290664421121335847085230481359605890750975797419022002247848274680402431169809495949716703091303797939605151111974465292766429823271700456481603563947557037499295684157310473843919037721686166627444453968218236393912171161412630168723798484427337860537564674602654093616889519532263420394236892369583015788325698621635204810569640516442478849486179391725587062922811746410826762476386111296194221784411727575795316967981941559231543996783302314611361148993148350081156040401412899036640098431572100799205619912069522818052717853794076065365091372540348430581323210247009051323320090034963704384634480667777021791394196824380525876935454420279244757131455293899407228760040636676583453137768239366882441633999369721204888685405271800544510941331222745937692351314184791301349927919978101570159725004363889427532338370149444591384501215000633445371893668016158228364193036595165325272245708621204269132283629711043181748622499002219167268077788131418992504209485665279737899799992177064355347466314191189059913465720923376230232157530056151477127460260101723676416303515474437067365462582303293204924213478081019281986390335550733827604659231449479094315726666221097785360513643765640933576014624035436680223086644415152483724692524412525583244390955520133265537395466401137562311236848343219346253743447066654498931170375392105988087144716357112375924972339443446214313456615044547658896013936960972480768846455928431645944810582111728848631218988556548386582482275905643902006053206714564505004113140814215391917781587286741118342487701009574907718193469056764093686347041381257357127196948681065081988455896835331967024139874362701993119965621679906642040462261037129326714020296658100121085608337604563048368089620470616097722824149782031207670384596220617644464944608762552287375077989169641742587862801123383198906798451282507122018948607746455420398278075729695902609612401272825526926866105389536685503217796605)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [19878920632903268532902857566501003,1203320871385814162893594057709058897393810,34978954355660457261204,309521169691611423269861525,61151384419650298246720495578549926040,2347403937116246814981006702746,1393959423431716159728032593769918753028252,2535597405583452259448451217580,733410395994252722708174226769320679974020615870265658,89526699554899407616057289979628399282184024144194,89526699554870824670630592953329538597403740780888,6008035104796686710391191723622604256385929331252345092511,1334051781220725281326331857564563595246037,4413800337063393750,20771544752477517619692218925726167,573443013760397257386458455242815202615742222819300353641796209743778537929137826701014382593620755823079,124345684313909361127844732203127353100001066939538878202949263990405329744446809315916287]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 20660801070886909872945572801886216843394460538010833393695326026362866554949135140230275853026821672838518828192527857926128822945817960473790659067723434388945410160845304127553952735648660426639015886195041293441154573592251245988473422995779176671434408436682224212863683150678159337836219970796374867600500426263532680090368162526807798981042323888340832796317051695896053975935503121766454823492861897951897268709557378486024206619648686753162963575946975746085249992635331422893090221936068749422855049144937331139641017784546324054095219681052396814279908114424338471115806467552361460739462842342042297209811434554142879260859810123021739955439664446708918747442325688171254916986733293515385213613814211665921276710037865476304315009326184175016615228008122878739652177834896248653059384333729653466921683652802834854570211985050911659283062248036178708041134819118641071685057786257102887998651847010295974709875091140239426284110895399166432490497222113940517059453911359107449052983793974511782661428719347814132649259863701394482782075072065164711701866672417744272228711816701031526044465897459085264040217574913618943550570989884963711799611548554245835447742498171085805090479034249602191531685610664719612581032946474324897342738993721596758106068713278333609782571442851928426300702617539319006812480210960603936597975193923553920846135392722870536765698427215005327330859154893732251285829191594818916562781981414159134147779318942231721653445821809205420561370677861449439935811675721497648092262900913541426055178872650720445537821261318454244763704037309145751897087635289461114595190206290385989611461357063242406858160354603938425343862527750286971606248318936778762636162157679176153224709998700690912859767734172666108095526820817921443315283556248447433966366134824620616317971157622928276308706754724717070849500837326990262076715318426370601308978745235311725483015874255497229044687725911125648897160486546353121804997980964629337132481764820200472759058656447542323652646875390750334766703091068189666029830340297207652072669944980736510617186716484230105063260167314186866180811554676244679574190562548769423013665034792591055743504111103306985006301945012297976432891850019150043455086963409222362560443298648241142268443006845230983963463056815238301158211722644657369534972935806045091236476954471526833599621017053471879071122942420911917245797760178576094931231587611827162077475949442624259874476101487496390104749332492074237689419142659205516817710973132449170335260991749743104750252900306725031437706559456765469510004379073643171944033609813103548780466994733365070590953694555470280045831043869131991672060991869118798939846317175636295276641807489134641855380442563754638030538597730949608748606342352340368338150764440214408261157441716)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [213996399507535068546120332,19878920632909614537132182915955509,1334063745084261069387532600878174953978697,27057784659200056784448370484611585982623893246649634289734136074056678248,162849659535547306892647605973307538301,162848117824794353362367227834316536704,11151706654370413859235293495050299835271527412,15543166972185881882744900586035638931370589679296619993494970220297437155716366777343]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 341349441087569848727842324105704246762317932737541818801298335370691781893513134122913828353405939093067376467687242255864562028162323127941051723597308056768907583209450540330055710747856957796943626288568158485076399381339434265699019494699473609447806465861922192772722793331136001483141565814764909184678166056790992228134607281839293509872895382475627557066184484570302248600272180361112581521117043190916766733127034189068308194498802691156554714212179258984989611140820881318067591335225825395672013677716842629431860763793413633085582775879657419524543282200461398159459818181350002987883740634809788349496011086058954520000168971211257683871935839401298940540136937478055063641484073812767631292056269261117435316808682922987690708104316322703595473839594733354209132404113341108626911698071542242676704220688761978727337546985255050057601460831469206766424785155027931236546799977248618019309502799438906852968661363551596033653275998221324299152510359732848983252838513770598990324887444175130892182630779630679124118092867008542200128058112717933629930709209831454796390901557316141114629567074553608546533226604293187454194582227313977741727909407484206193005035843953844966547719205022033982206287444666055901638801863718707537571345358811472090645348859023048439618863922281281218445879916180426500571014514898609887508375187111070700795136423162728315486185015475853839451486570013092011073416023950284003366690910965106129071484685431354292970623859344744922915200304141165339126226024503693481156982324834778715215711824581207991330614427829769633289652682329194627690209231555779202049050208079609334993302704032329994233532126777381535293932059989072463386127520273018293601521925775461022337590212684053809222600269092605054982912540798441581372324942827834984161729173270789424569975979962827359328435268254472220426357242382427770035700107052502311072670166428349638328212583721307797426269623314567251867573353564994506128823889395394410433670622039614255228138031659011752131912053423992184370960915534835414330052683991348634733818907716861416736513861306831197096447126361176323367780084525892799105308458278270125095700717535343936584550272389975047380620509403320731490005799823165943443583817328552738797381377369510866412066799541245497144543194985154854925798161903082793319082640628805293379413012915133745927088430205935394049793515611613683952206774450781215602830272160711276169496575061291841732289017992055995983357697672725695111749554644557849608839492809808499591477095846566304908401016913562631665451938239021860693444954419837860492886779994331530111671099752503957549503847587739490989974683800246252440397197703866795158390857712876965319234142639852397038471005548278974840404628815937047696678297607844945571925096)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [642521572183222312864880513917073539644476,25475320552990240451914939197471808,2535597419750767988592981982406,206049730578229280672846980363557878987,113277796235978939965099261143255844133990039108812,2367208559893173670125339950288,2337458096429535996100436442398,706454458456824921785303732347384430024942096386506033,2535588959632727137108580515154,89526699554870824670630592953329610659397973228883,2426626053821199772081792400761,267190907484909716280065402,309520136601788924071296379,2426650234699856251369439313276,267202861029165454305574269,170160494651855498031585058846944705919,3723878398533872699535383084417,2535603468070403857581604027778,2426642981144830477203334184323,112911930079565472112908083648183612879795144801685,296218705562697083891957142,626986454162975978470281849819968116285357517884285485127086718367,6008035104796686699502820677369264995444369466830810168758,162848117824779846252387611735712284088,1393959424324142216142908686196734075813311,1137492578816432560517221019945269500319719380283768258,268409573888073338362641873,343791780032231667967248712465504547313388474840717238297222282722101427125716,2535569614458574141591336664533,24990117459609284327278731935170007,9220259511146319871212399421772881829071529601119730744792,34830839625847099538908,296217819037996687374892509,108808341820198209905671646,1709659701864208183670405047196437050998243,34536232504494134935013,3179132788434969867679572082150,102820920807,13738652982443028724476921226966256484091510251,1393954771863897634074092755591452001975795,2317687330217467204192226000372,374782205260624452956700149,296219591006412619534024182,208709727993247201168622592194142780922,2535530922338083682830466825723,20771614026330811922090381666106877,170161062103702011265764443999799328255]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 28057422086997078532512926166575872335524302455476354716808819188746046673057982511656474018511312425441092145288439591293217410888246333718152156613790149400738598971405741361583479672598852214581930470245114280187645603572235190592537672031571206809071390892381464852987227767087062685063780603486612507679726651756557443713632247413530379660784290383783126568202430163183150996430156987126245458488087709742498847419016934256735477700141069091046683740273088901731843115799339984734430261616736838047347801540095330572494403413436146947378817267447247419542191355631744314630786657058527737728931866967119759325931927207265019903857838418262440854614502224649603480140204703712219174985685096425518394222342731921874392944728901572227719091123848697909885667218078680933672750041581083185905489064144136431672599440885107302589892391223967966367229938991169694312790735753738833339278253547041549850276897294767724780090900768568384570599193391173684825464333353883915064729030972104541596557779137716061117970931121353202355051678834778410128877107395480319311137780132121825211717004661113808581722572011231390016613479553104762011876956671961017541665550330778004212359140644972560407580446159833954725510297619550002395921497978708460898352829530538228501129392931467073589159988306546943868069525252350216440529927807015001308289878539163021982756404569831803867053652772347331747328641330325657312694015169547394630374218175053781095736614847925954466582653692299160376064524434549244111970121136082649669543695334998875172655061128891953227855160153494307113700498122229823471461393895137018738271756074702631940958016297155355677792665622595369699458430822751127234650406482116570511558809818308454401066860082219451976949871474622149308044637315463562785966595950239542489030147823347866539840771972007916419175773585478745149938888952305559245747217920115527923818028366109429657611120391561249004691309941339964519760283283785906691039064117573257626024527341843730038303925185830168138180332271030892848585244782195789759059079070942177220072385934383207827270638727460563396747836405124069477734408380704317269349624547737703807797034385679043636020796171381613545230896888852864625883655161284434188679571744466306380178534602363832992298231832878746721013172769960488070289516249799398741629595332007853040061705310685120856308676240605849719591516004832711432511234497513434167719555810770782393718221430223130745074980703248193367299759798383732131723350695590098272781456099923606693419476975794352677440923207454741279927590321544387192116765921175542601035882887477552570322295539120817792579886803258627603082048225353663724659513753986490033916092411109396960548779739381354262602109092372353219239613107786155835517684250364503239256760715564187439641193616295790089506369886751579244582674488051602529860782986168392009001697684271546733446949526152641092934868166928141320906371519627832)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [222458880821304818114903553,2535523668783165995058103533058,11419315607386848414798295145739736642441920008,309521169727433477203901962,302259497341679523966369291,11419315606722964682687980885016527695445212688,2476167837747515523350016704017,34536232504485276040723,158861893953037905714242434320496475669,37044989691937402338838,2535523668782013073550811741720,296221952477919619175398937,1881891320660634658920253505054,766337297132499328586708441221883909654020089575784110,32616077573839368634031,2535588959632709263450243612336,265991427100932333118570162,3109852876785516261938761744051,3486193907448908483625650732725,3050406367014830200567182573238,87787093697,46773449806562797548835063150554871227122862669571,403192410755206207710065895307032761250601056194172890455251271478,733410031243351348551237246826566009578582073390055229,10928552191761479291610048695262927045948784579,4159633293247806316026236190660,85080409565421719069226891874026012614,89527547026786383942420590423946016363536430120931,733402722753501792378736303382779277913572776336605180,20771663610435257158502514366955518,162849740576029853956283572223443714047]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 52830495115966242104485256096415825151814621640252536928828134310609931555706776386405408867036002394929466124327195908083157117259932788621855758734825336957527369629680210945002402448259613528676184109860124126944415862945637764536530520542814339908494344469022043189296554780823239724979837970459148353293212421236721023738114669734935144080225197472583305738009330663207165303463478125151734774395663562201852262424141242327278731882161780006952709756845126439433836292331791281415104606181188597228850532786681126358015163272609095894856296822143077622878139677305811142043838163720586753256072843818910203137952756083026314989628482063533646721464504778437639848249682901255782194824520892519581021876434211809430049590140995692144505796618041724151889636719245313630084243245449694193401766692598082163986555857220884818161402548744171956958376766290962348450992772007683660646319793522357143963639211728408180132980622099915808547314291040094481646098691911326543968254180751130830232154134967186751853026320308829989868294107445757224193307415795029602163829085503725866395535660218148978725657744190251633504034310971533753775541967891224965268954565791985538342257340422121007046210719025847753861552954430021057827394256486870232500663594559092120012026920820680154094522836460672403672112404074476033266723182724448426201965579901539464687842597722744511905731200823257749682936922685448176608201190306439480872527824834056770102163266661290083474067510294299668087240061200823098709685526650341189373360256933974779997255880988318105316117469578048744362048700118548955127911253039793752905299830222138605421026424338571216460574065422712376725004498200353506488501643668639275265466831406014513349643928491199312094301545548593634855792161019339674027775345739184949620098066563553688206516084089539941598856041459779102732246811102625092342987901822601344300943833444958710599720114785760433587434695860684485736828677243492218978330507465791009042780166968525394167069592391729133275888576249245829571316781064278075046677974047933714650549592394373602916001882941957851599704557478782528861144309718867325125667036617759975790010577315245782775873415745313456484000361409177499102629252582876723486727288066983332863531119474843208145392359442843247540788755618998470683837015978664856478819635753566877524186620488326781508336438280331012771051481905067423848576669646771117674422656699499712608880297512972151017417320893013146862366970227587216813545343872572485483757566256895387973070799188805876812032027387100085279751067097860171550473934137946575452364229806616084426006919354302480970213665679991713628521328205209114286827586526233199196547404831933474249969874303276808823533607413961995635497474552559568526948556243800867635446284776483931832107035302154134905082579331372313436132955648216227455580242939951173587059033833960107748733086694975669544418601536999970478)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1334051781220299367084837837651829027684408,2232379278660716189632448349831473564958779,170161468296723119282757365006951530556,27057973405160223687045749560173203239964139147283138182248140727714824261,27057892512154578617728332966535937680757701240991762394309481238827089996,36157852286441914810508,2198811229289943919139390079153,508512336237757939233561363553680817650381619911053445874719310018,208698693768209177803554084115024888003,3119763660248158960297195815237,93547033341369546459604167790569044849608015429964,89526699554870824508401095601209602127557844976093,942935291055410847182377195087307904277754399249842687]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 803957881357456911304535597258538151557889717656508025500653922766073085501041871537301518168750130838386345417224088151420340950465075069271876576392834121535440257549485650997164118219511482996733492516631441853441870626053509576556181524787325882515388276897115951203140888920408436374378227199740788115179660323246335658922116956682395045824393800614453975002189743228302293381705682034630591390790761002758410963872904243016132396651039885927600207811850734747528429026161214031644913359019350868051356091127459791034399798786376206382564214826925144884437249807411590210990044389382806957606388084939230622380551940720181379527493472693399831780977600713097538059943916409558900647157888932220443206436268198260349269861034563567751629017387268573816227354788306504587570419347545256287418413733495963652148552146376196166263471509880342424966519683993170016075637084603866965060572191120887325993431254463588525911705893153075348413418305346630196899466766707523482088613726847899729312218780725488216170785132517337484154757110853119536142324986811119457796646041457223851385214232586146565555635329928384216431157245268663749033873383695799879566372709365097313234449702270107956017746990969008790052250430084953309907536975204926015622002939605684855260573543045054564453497247307352461478321693941498427178295616149813166627753694154570166490089668955228569878655559369200739414569796487414147363268212030357209368446868887204950808894346987979426820304208764565540195656917759225541014318528742152768463143251690599757820980767022082265828611901048676068438317854586756646290994023538088125526143953613759494453872179501731009387425656460998257831476781673384591381615493497502629404544798642962525851545504022547468715896642932706266786397791514534397473476562542165115537855247632207466998731262513561840249160663929127349897566293149099212868254686489003884985979813177739981230734897382337906660699473430377056816033250059484139087582424779346214327065579100658666976987580934473302847509886503846040348404389947880921009536836276859216459934235639097192886240067133598902578023535718910828417719503773290216604533283897817375752651188304152035665100387464916733178722109872486141093715804019562095732029620118905455028615795313718136947704863509930898593879397626076594423908791247706987225985899678162799031836819996094410903576765263909387851936867753818061778428038410355253041107252691522169977778771450427075896470244915638208976308558386476077386141138250405025333901716525388963173505102244444124638176351937067398262983930208071832870144096681977439385904623800672212948410627107810040824742426351055270339224625236309384199254874205639316203330410720742091408929654446437944911590929052462519357929579612639887617718316005816617371365580828989389485395911439516801583904040960396)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [89526699554870824021544015188767091005824184009222,3060342537476944929574579094101,3765457927076233853,162848117824743575083598368853982888749,10928552191756692385432713407614594038409642803,89526699554870824021464788235474550792776565539637,15701118582513845447306146016933473199382840121,6008035104796686666831060668027707159128580878672663167803,3188858610537907004,7847110571956104696161188355342495575538136647232077710146,9574297667064659878285155727262531,1143474871642464136240306358576487459395679894381511497,93546632004177224145041513880043073560875596596043,696965418741909699177306970215297899217742,3138931043004267146539885868558419523968323892216165483355,6008097970562032827354192282894456031866286346009757533064,2476176293437887186513141908362,25962752021863400093087530717987723,10928552191756692385380723546010420085570061244,89526699554870824427241735743557383825175107552194,25962752060549764298616001279280067,212691976354326668738158339175711458245,30507051718885703715301507660006345,41525220035057160345381894951021593555884055903356194034920534080159695825,2426592194600280806806374532050,2426592194600623152945822122964,6008050073499266245396545725504600352303454919097309971425,2476167837747515523350016771042,2476167837597725522666743874532,2079954477524421447689184363493,296731033794577424072447524944951995210294524944544901018039950151017675899903]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 9638136194313741646725874365482137895329218857806810498357484487651496669784392021526142481490905057971561293725573878122940835581298266118875527953548029261276283798510565537483333263525293635523370400261514335168369699498894231523557878232312942923025537680615609278660160907024755505496175694821300291640881075946575126446657853101632305431259370449227578305282774041188822569772115160050625642018767800458505888859878827114185878529577608745356903410648507580345419161028462908896500732469517719667207768884763966476803848398543667002640123277093889823525708472356974828637104000550757614749583450065366747738610210253082944065341127268401130442931684996976161847613969665696270924912958920846095166461699683823687048621744772344098976437197890646422852530609483959105064091004599441847887189900407061068860377800547318344279329282944528104182728142427235924760425965756913613923636304024582940675603394009968122965839662197566473746812557267689259706124575939831292871063057933718170618634709502064938013790806519805424536165142860587983679408052338383652550268327194864795764319632376557975933052127455800561946253061663029860519158077642614520914236319799351141837373111375337543296588307487611764000512732730275909465090818719805949788132142841402045219397389918548906564070498349282338857107806853314663391108445797045189536105952988117545921765464932849503577650241430766293894347849462689939949633379725120996015669323824763434109876062285647726599210489738677909715083707340004365363483369910915406435755947448868794713024422748117192594187601756026535315447999904291061744010812779004903661944877936907670089005925423632539944989310995980380616998652489348601500179343687329827605359966008543444821143017044750873965954938280712371602843403859854429393005408852913672285354883173762839927151784518042247267158880492868968619602514966215240737464865144430849879796193173312458354820524477528746558082998732424527466225750034829076514449516167477324956258750684651280648846459081834723683786724472817691175484833717906938554042614823831900249119652008681312312772257019540550821470995959660471996517476337101336657961367776082727370678281916205354272581938953854912842721108343925834426799475076318733761191061042715646379109042010480476536639540471573853092270610440352547297917855931585798745663077173071903488185789799514668315851543952351267637272164461439551731950852905967519220549441825467776430687077444645434940909313745137984355800840854197804297230885066404443036386228032566288373700949539733541708348283010261090721181995278778091591821958680422917664659877975996212177286898354627958225542386927443246602337723796052941969231719863798133469953624058927230985529503128961895506310895755508884506052060012898355491175161449251660263433126435122141508148963231873230692267135224559814481936612844160733088)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3302952228905177869250917621821037108634869403676415157115023749202968,64484397060996781492820731775785131529823104700512531119522876,285341175325743610146014271,421298384939231833112726089965052181965387883696860795338293691460,25151386377154547522457341328344133,2426592199176226392731368244296,19878643283559583715376343062365258,620406646135546070380648294711829118871293325284856105620079297623,3451276365806184228483052244527751977663294239878068930916465366746209,5149753005836674535524785402983659251321827106921732288191980729484410,2079916990787795463261488301181,2476057800112021802302894392483,6008035104796686699502820596209926904064300077427312247990,733402722753501794372902904792648205054699637927003393,253892933046530587659297551529978938626,296219590646071882986571012,36157798346618735215877,131787672507960654454932742,139580866872114173768889294115511878919,1334051781220299370711615026334713416500490,14929309438116340506527470846690572,733402722753501793043350340929217303261617159347815710,2198811227815303293541936940320,733402722753708701339897688489445188344873573577344378,6008047080343913198615001177747341180425161399447607494071,942933463152916521023073687865122172978228215659808200,27057838592261244046786409719484804374680687480934259265732551938195473874,27610288345974787039881453430763404916012802788194909734608267627595810285,10480733553336229926237987096043805743793773901273444723934258881670509281912093373460436877919743]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 860767034818532937965749852873062170597933649028109067286601391987530490652299968701831442831106962159868416013798111308579052362649704203737536873661614338460456520707651518594269419352298491337779771882878713590334921836859294875772979515339474281913652755953179019329004766911362942558349392789916976443040242031803215421798332948834864528134635509374186498604268960334080174966129957681369807931210825373926092804005617730263500415583419782589975055400264201244379252487679324839172975342200246633677584340452913499276404606944593833856487328803251307060528142385943029387058677984628536067219650677313963547925683065972492645473243371224530847759324052467742588983613579075938213853813082460783563474234573438473394734934346502625096176832208849437891852924418277693976686179995065035525656237226200254354483903160678204855852800851092943324739717655591837466737535642627253340264479746624707238642402741875386044340518773247640986414693371430657178382860598393150123116107911839232414611762828811984372234557861487142702899998837693623873823244884350382016208653111894158046485521835144194006302086504109079921726651145728678343098411326486243379968433770398653737402086777536906232339887933009372536842659559362148198114036909092690446275190895259895506965544746036761580858603619941355236506773122534125068525214289174625700986070830353157920213990624913249963387194907475246951813084666752878933787500118048791388441661771679529147930541083232601624803344322551548416897999376985562631297223339754588275204357894634067306669113962254728732931637382421375391027017776571691490249243549193705735630475269385907402347480395082443857285442951490836877470078487237728213091227045536030329568893035326366510633552456439933523899237138337894374307170189256434914824240649987615710859425966456256364873441903969398226016411607944396076921202086667646292810560625800152811198444273796657708929664201062837981317658114838121826104168378362371850043372705658006888755668161442976663844868267978305823307556214773573124973999266223100474288448937781968299412943237824391518413125786304936176843948363070569131422268341715182752040547416821443006211475102732006966599309741278910701782046654807378173087354420099228639151407684589162105215736919680430195168589552347075121048350040199054521141485416354440727483077573595331351202031950751670657177350279310524097343220975120491046848175928135279402725916805827657899075052975843460765285974277895585712795844207964884671639046707501261989374678255636493835341381032779951172754753025611126465103484523995441699720977382864169952347759180771975265690029057769571390978664960473047676296685191052312413153688407220265444219851409101338822989556370393052690815657873812939165630223397650883060653535321658150628427151696922086934904083835104816961919437616973210093491373)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [733404184612294091627807760955485983542290571226433086,247851488121552669458187842,3070322220855733392577748813379,20764089621851890556142453941864548686942997012923920702124970914963763983416078255719,1334064409535920452018038056508811900241513,1333989300283622904798868892691269325702766,733410396217303772708588588574565662973509335740991145,281703477394408096768476843,42188542668181083389118699388527595536438871573361319053407276399775631030,1676988607523698393455331857067281700603588,3302952228905177869250917666438875683088260811722581342740511932991265,1862039549481018454117145003873,1822460527073231583512345069410,733402722753703254826562347221323202723384100899407762,6008035104798604873942034856486892354108956439888526198709,14006065903569206590508691727107916129110771642,49217823578494457442321661806118726905850118859159657249654739,2476107382894056614918649956309,49217823578494457442321661806118726905848643101599570766743546,153828310860326419038043465934882167770912929073151]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 4165701858237585544680901691778006270700258875461154957895543887063810486782393823812700159405319636336475675897526346419302709998693165908583967347381666445870818705974525044974552642306441705409044013074343395630562326843818074305624804727650362992867071481321430535038687427950074156084855263201535822422393525010613731494066992018668243670430562314679871995250803273346719779428733824917133566805462732034407196276520861766403577532219079350345979269114995757350379155359491225361997710322154956759499094788231198086934473850213344151247813963162599095795432073288390786601823245192061800660572800981212819152912205469763608362380553730174265840765795030565527921269294421550241209642590872997693116664203027982038551240268790496774015845985038592518611192793919723718164444471093053738967293907028295454709673536623003494689299338371599349013006153551413161965835175646412902694022218853239200523224237157047492677692584148651984540519575971055559113546819490466487215285712515105464407419956497637923773033127901166190779908348777971522056005140917432128123964188161386494716611319801134622424368433304552811056112818479041273370984459951492926207656949266592534761315819372799913181351812671448026479416878608861595884891174950981731758333651835431354549372573068897322014990906668757516003714544731068642087063054836166799262914578990602107627970781928899455855482008693386422171355906452200951082646650219613084114337940936081121775131628003395427288394704550672360542301553060512169895931893344922641368515400813221618850105333352812112778527302901996145346629185205995242046757306248934839182870670829407162444053379248543605582581715097179280295188495606605074563921020906448042254341575831952197276927750489519103378662565805477796406775358226494352665113584783569437340447853704320345942751007801121565163580122241726479333693417909515933815617100460894809697065872529990270815530306510659164076223145785185275345889143998296404595291059900533690752926944438997256168980803432371962608447222493803624761010426632108213586954817368416726719872170050555335810818527216821580245899684382769924500925215402633018588404235730530274611253206824708412647708639236049385209151716118961920291118306831564776892606680503233646629625938844745657372276979149029596032344379116052202666269024888489471535952544584459453781099707100472925750470154271408451323322194171793336542134297588997978818799608040090151231235778830685202518390527986348686027654687932389139342486502346883573279222172697396960799939948883084746203374549042085755978202199430349465579441918673141722574348255638435912859441925423758204517951214929451878439074550789787670637311872081677335536870969746194200956051970764800058949431650899616382282520848296411893362240912767937699266133024989476638073140651538113795984050478136188645645500991949)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2535603468069250905275100514315,2535603468069250905272952506442,115098963622114290957009255160314224250896265267332,6008035104796686699500161896661043293692395146695536527574,696982703330798934585419080196375429761271,262366272811394557813639417,28272856018303744966025948090308586324261081572450311867978374955002415358,4139933847164813947007695341823,10928552191756692385432713260040621657523636482,231611236528933846117854165163347410919720036830013087906632038323457116162314,6008035104796686666831060667869250834100052203485575792908,20771247559810670703081429056571663,3451276369421843867923089366492747354035776559137000960420190694852885,36157798346618735216918,2535603468069250905276174256467,162848117824788308733179082679789210038,2535597422113104177929279916472,7871630500609958694669689288780878133238618989166985923010,84415876716961412427884176114132699587,6008035104796686666831060667958417580205091388372936575428,2079962943547005683051539319237,733399798635189872640210584062106247864770393994643927,89526699554898075304937168857786832104815527414256,25475964284228668315065507451947505,10304464451482188981087557903174139,249914741236779914408501571562940058111]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 12070565810427201747684236004857918844142184274612848461441376153883369498552684439393389037959357242816002897318409552271792251462946339759579241487619901973741617179904060193655948940777287597022887041065560622907741166722947601138439712402200575671923845350994238868931590748231895953810030897482271912406148127980611311520608804306758581797652452197406682057601511219592779586520124874597299845022394246297885682152457039833322057374876371810187683999224112430454611520486493905643083862863614741057806521711841999930287730318503750004167289811663891276072761084947873208010439336140979413668820574970833021504652670095604583584046812259351997566577319277676767624743175491562114815738105028570648579387646542585673779323091873115016664381582295028949100272864085567917197334672747621135646734757703027963487413191361266612033469312681648382105731362943794569589755910085781143728521613307659342105423761198426016903994245341360310578082148267672338062402631580082778061592079798993113269541256485590480685129648287830359234721128680373908129132400630405233054458339130658481621933879672384732574296274248116239182916565095187391930294165256393303679733385880932215493829805936723993770345257759237921436621726095328232597047365990351543468309940641028319443832310680060577252908127544610944376055407111538580954324982392274518016889514961894381539932304131313400330836189909320061517162029418601560766498113339630557290091610710861898860456509963195561765086795717942627419417210730570481049850475975010423611417983825900718810842396639830808785414765647134712625794844911717101429102761083383089332731702270178367803916930634817299863304383327074410727823695357029337082498008806990327407756739802928043991331899725291414853663968931962836765450561059187888645956628820765220791882275227317385774607380302471644264473456722291883932410763247377004159084401459058946922188530922618442038462173037894827883254367530635190378021180472571637574723548868411095581116221057979595688452762334423836364625624104706233875678669671638788759468748372528984303598174917464728346909023554445121882397822194837292886537795111274894382315653863600546767895468309016302105196234772208739912396591779080776038782267244621123676803847122342131978002563418494010446364121836444408235133325861949336558780466008708263205388868458843793562920422033239370850959428761522958575133604791850090813360110055596540139820568070583145442991366629893317701971251409314483002814829520919119827767653788774094287682453426764701147297704407143827044399880012112889652078150404567181723540356538097244152887540058007396414492585564024597100802548281607704541126372526266256875497233555364493115446316623924927623069168764053214923791465395852403388994739557177605009878827878018711971559199228754692622189173473303739126578006142396694080248326558170823830711592352289181252419329940)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [103972638541730896039987735,2079954477524385418884112402968,2426592199175938063399170558489,2426540204148921210469379688988,262364207046274271395105313,253896560878414829542394411,6008050073499266245396545725039086539318775734245396531811,162845845570914751421103733131914988204,19878920632903268442822050672200493,25962752060549764298607204380887859,7871630500609958678322842909780688798368644980091776879419,25962752060549764298613802255960892,162847468213235707221909023668275170112,733402722753501794372578336714129929538467246747077448,403196026561974198402633582795151790865296155324749904107021912906,1334051781220299370712058180588635751631813,89526699554870824508371356018668294546178775632843,2794053188477704148971835622525409406865096481852034053922491605612695193864522714,403192410755155308355330958723861557306341368235417173215039933410,51628892706924859288485034372442040833427433444524593509223406,27057784659199854887298963966264167873215624751123803043724764948674333695]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 641022141941677188155599031968975745055416417068499696391153446370670991623334258592439233833123815215301091089646094386973476956367860139666660336890993789514604873779912747343218393401187138414435215751128152412092468220455662307606458169014552021443294387578365103219162450193790438173238109369316628825904165919465773309315279713474290300193366401644621129968475615562404564809052886745518089612360503272122195939197624689014591490137476812183171777615744163801018392639443813649136780392633685342733847299217242600615238729285312405207135166042019053849810100623491686080376636868503246957746597935379002857027112774279868131691255482178246917297928892028997273816005899331377885149079943365277025424077657983488332611633138889162293784637931800117180951615316551124259363953590712403580052096035132892089628977187776686121460076647445045192094099902415489608383657445030114449465383399269003620661158665186079382879057871464659893743926898825951851362779370636323859259013398151911277615934135430494614889394392165277163972653747960821116493781361730432651365536433193834447553644029582213642240821974223445102948749522271000283751725044025058546596990556333609985190314597821710466835492300818988179177670667299921011990089257629040654416849791691096379543394779076583356252120842746771853396371353960859327805559593312537019715253563030788220843474680038183855353166157152624928882895859756361880340742983070923362503119000901545539973416633906678972614483043941743036697469789149549446881394302306420064094236041717594507774857992035372385717121665002571268693082594521327259602278845474996240306185566996387241237476721649936546972310195289863328294103512722570524116769234830717537941997249652414373596378766464953349205033700951647581229597712743656360496923202863897457687090779541450147636269571905577461200151167492478930712503646679713399503053268321419465363869826520757376288602940422414199150088459805764087502727861603325485203476892442853937334286891945843343223909183829942705732230489738008138326464263653132000916916946448330060344225527185553672002302076525712247316751715088136980796621575126510482866920471070576352677997413117010429881128984089086787071296842666832827259471979659664733263146453760705786182945577665628282173116175469076474934918972775789303980783492364374093623953523405228780288329656865255137350197274453042373959305104282297392169699649044447180547592775207465194953451336723809761866577481447088042345193748914914176747548764048363680009661714679458814409605164406378161059993578779616185467137329784882144262070645510645848515886371204607582783473023538648582001538646985584212047774381870705169883627966989386781406201568325725636727685324490012700540660793668581563247996104973300190894184204814914065292491068275408820718892309005423219624312198211564)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [302259201455001486794640583,137392082461296631003561533267487826232700699331784,162848117824743575526374289618608246027,13827796077529150040434070631702324031635836174,139949308749822101061003533833106374730795984702747,1020149643147435606572920229149,282921259560937452513152286,31073919300012798323253779356962079,139584334732137505552575893435126678679335384861987,1709659700647402259153704159668426920414504,3367464096582533139582367190313,3387146614605051960187308068139,2832579700150223467455416323372,75109252228188723651690083224048454963,302259201454988291581365556,2476107378319264084638681156917,93547033341369546784122721448995771630563133181239,3724019843740355481460597869880,309517775202462663768591707,2535530924108971292032836717980,10928552191756692444873180615490098109290040790,70000200984092743444374041719941473246265071744992129244861863897048247375441318571151232859020086783]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 30414513131038460015195481073715601373530253045236490889694277454723596937966810359418863917997881352566506240510163349873448644837845556659315165286989305063381863170500032751344832926985707718575676061525402270017328553510752946169336591859346828793860737745179672206550991072798075515206019695756978220469032459915890816946613341785392939173078419140258006438417706483526829095003120394732272665585300278943227008488752660795458124804678542461163817071878289239575324783753852749644880846107662754307123027347105213061366868683216786014612016644525636034532036421444745040690194179375981368327264995969126418016348835280453404404500091747639420907600056688211242509162042222442970938834226319573424860538290303144872755931743686432240501610181972558919264809327208285375268930894267362865255917967364720718639328992442552310917494437647825831370798848184596764628722134889935989227801411269786247202529988946838132492291831821808105484710887734399790699203500573108394077724256182979360160451184464283523738560320157714762924146258546706994543831057292420821685514538982396683702570534624218324752775090434972518517575107821614785683130115249330153193254578546439540591295496284315557961022977512656805797886785164297124036703208231551313108023002101083042108155076486325360470425925745870251273980769382728417836474476449526946133677612197216545289429679743485838778111848533343707697515337442098803158403269012121228620497704764969446772928500116620326963953022666620424517062499922492833151681163384270124471671060633972097312437575091869740623211368741575225908691233393021311516230939217092327260930780417130572137792082283416568965744826112440425454493029361645009668092455624461037583031912067818308365475376421735435302797466039600882144942706780658992295129867344437184821858678229346340161578955649533162241248522677565170208067194123710332300017993294479548918887507667299953933821336455586567593991932650076487012429058131295808477372081761399950143873889642032420535847616485901333022413373900120009905854111429002390591302695649727461151842792773368060923699245854564052896113076336236564737128708546751855431072463384809146739580187184384866806666598370268605963546184288990889439863561221436191274866295909191893258256996286981178819937515244300082867539345869683513037887402264813368477962461959085662693849473178457159514019440464737399789875914571402456986064566198089686624223882266589312448391457714801196297897861965089971142521547313761254058053403042471401236467394515533496237770335355009747985535207957854596378741403519838839523625758896415966201856456364473148380859796804528453868943699503864319102477240551633160581652024195658765057304074886569760622084633936072155630677450149079850644579630603106824419497676637577999748365874757908711370594952496936128393094344414702455863492537157940151320)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [265991427100934502077025806,1334051781220299367084837837722196428869186,3109852876785516261933929287341,85080896363065286210822361660052197061,85080896363033853696772495933120106423,3169280050826692272139925966778,19878920632903268496871861524287419,36157852383216118190012,49217946202105989082288502583820622412782878927690421958037438,10928552191756692415158992452352275823077543924,6008035104796686666831060424609081354365686664708068757494,49217823578509438726134111502417499585836782994697598761095167]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 22782431461789506720079673790338926502789505546585396056611481650737053197074601583213790644263659677640777583281507782305755493901590311200576633694980427569978983387978580335532478592236924602368983127105156893253622581172195701035357069952151680768008013335447085599826309423548155357823316474973351227094446140142659846623510405226370091198830243187781304738095808829979913155849944811921009339099079130996670406305306912109231252781675724645154866859045188977503979389613001424592931409337724486053206005429177723695235013657286370947453598084344930148060837140800888519926658066503532421235461910531060908235385753980566182504976938243699753521215171157146359447054471133562558917273618484920555209700457803306166354882180950632574053287211834801242983669647973724968205691140041131743819921016761701190909729357548738017668784176113696077241523431210267581887104863504632441784053163902381367594801678881243005033232440344672847787104308566763948282278009260903657248177012604907300753888947064926788505319400140860063677940956941448239057886229933786012363202401402322607206502310116846560946174220634283921232201794398800964155604438041630258345696295869989132127823936706560626327296456667355427655169633737689220525392493312378213390715299345476618289694885611148755150057932312714487142207473353863937401056824793530234147544348788333451819634708508329322585740990262711093880589828948720008845843091125569504735476945828368851181977461116006889692121074887691805954756721726767034885307668150589880974719009506966480656864904307125206191132102880387487919678997404956752495394024898301670933455236092223694016125972167021689166031205314265437520544167258339702740110625735175849215816474119700376337026954687577106475079808470594212157479834545892161358845979076440803118484312871903303734657892515055876006331693817618625310937598060628157541157593203630923761062677141492499083552328065904008835589445064049156795843008470442526662691363714572986384941475177014228151448965512569708068394928890223865598072507313370043497382830612581853039331577275522713068168588831902248967549130591347327294234784330732627866121672515465098555752065364035241175615841453343796743236033756819508146034188654819374722092605816594893024550980524405025129789417004948530217680361281833355395041806189815144095590783878320864356388521358664569955659383491801518663175437442395329053636239677717350213200846890155373800937525238746023604755404242699116327181866925358541065495636433770146634067979755694076298263021440111047307613812929943490473175726916226343702576715161075942378145531445519134635318122070739945827597879459938725408261319394163355255252924060091805272333336939484875099591179605799789031123272647552968415931958280801266733018619888715355248626985436139406042452964720572502056)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [10928552191760019265155521254501821649989881902,29856974723800044570458011854950473,309520136673969663410491653,162848117824743575083598382045168849295,35274102256442298290577,35274102256442300125597,6459258180094009558039089135465585826745763941655926560611936216315031909462556113458892887146265769687929266,230923427035490529360433587,212691976354326668738158330378813133236,1742372670294644089650528684929553937387962,212691976354326671099918052357953999291,341072271115744354732030309006234270716183353736307460770305810133463501525503]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 48807181789527451830511759903548735483959817724254014636071150527151179488244517132186372491679064542690617968160305520846273262724607529020640669126436040948596523025990924822820596279220090007403612203452072860783695492381724475555232219033370754570161061479322501248531957750568213525568653782806288550167384874049009298974219469511130551285308719488283052783237563399607557917908045305014507289824315852297383118196316835359312250951158042413643944867399371557706583173481198740057086962732113532050850702553430386717925133711308857821245300543942747673941569589821894112567009563086864312038368015511198639428587745048792689258243149988184928701428845964798098045015329165921919299920035195926220419153365362323389689300346891972506459222128231150623557394050996291744453769126578347234222932201625223111040651159494711194412138858743987086282919911499851544719303149125962436227284068644935597661736425591339795196703995491869150536331162689817678183758002546171492773773485208652157252490746331822095936460472221189502612182890093587482802469298816309606362778069946955858800245931609516734230580351131210933636253503407543375945637264900227971026638740090680445936666320352795831456520195050479987821584097237485111207139364340090557324091170063616485545333427586661890228468160705409853779746206904999691040460224217409530904134805260436480731120434389504618780741401224363203860256655916496828822450215483984343022196422549795628347789850848065799498852685906858832367978649934870724129064963430398558888767284629078465227132150885876898883417025773816750785641638725228259412229798427365711506374739827905441347732716303236986998663480875562277314313009423627088333976911121218694876695851535017562010035105205457674320744515209039601002814550244583302535652631675609440644434916813897041874137575480878067160894982535211248087731788833795652028364004303816446335239838991608825517544499068244055225249887036200171212545151374835369814025789555919168836596351786838686968867350103528063214810848143401608823145553918173119090968810617509320508472682829640725262355809812108168549041625151094967147489035779965874084229457057952790036601270078142384403438995909960487606913460662655454593392773535402451628320415928363482486392020684827023485652028841007897262272247900995614574761064607681125667759917137325034051778989572053945917132543343426961801470268447209570212363835905805892210901468081904443292126656469609446639644262928465394602000327767047450283097877223386937459153223377168579436898110264724540991641316357827320454936954896216485092303259297582374846892327546429444860679093917955649515315003044434851550028083825031657432758623730332495411852460946407089572385461611705451663846176368804908064205062088492433720503364861768967193785318145450326779584828479930)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1334051781220299367084837945810787046708008,103893619497,253896265712290735001064240,1399403940896723705336479984141487866303324,1334064409535920380688020444286347248325563,50222821918198244626155815508040755713614360292487082917385175,10299103437341526629963129620512133559373364873885935916031]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1801972141520635102801162721884888497459824262131194757745766303441558928057927746428330439758415741478746590919829733545945175944569529425405282316459919027352074642018970779470405959160925672965761964287229254194116796193842158546026418665590612405351692506402838372950957688219271131515126703772386624529969019003028737411262666010988099280057665489584121455733658166858053698131963735224760919337397565783619174613898050747565600989630420036241790587962940709672131457776850562412547215128240343970300427941975668398812256544607977161617754234792804425118536850188619093936212670647572604450107126624632923662487563663428815781770883380177972170405606851161157643513170744272967021282547718042202118590951142846588039735287382334626714616673569190204645820244052335376818462530604384727960645499122056734275883659885265817458348954906082286816345948207873985722895240770190765570799011847542130756030305191401793312418945585744102612675940217249751396175467916173318939658522803446621184331984737793317599595562820147046595332818172366937571945553999900059354124612160997679107684855622323245580027535843884532588832542892334250325809439590882788673539321948438676943054934036834630362658015727840551989319451887930389349850321083847280317702596849007453127969167546883644827776862222390795700128395197429586106157375598255718843286841279882834572843691680763762261333272537535204203674580349455447166095699050046637580962560498105217888767742540127835798335620003901620923873482215453653132531066093183400836582548657410176825186213789702450952465946027773353554206821207858800506096182614365901122710516167086663738912196473661835236286146967141870547486087963360068540333568950592289266841534237545457110768550485318983603314314134373734955248702908513206110130423743055864769983784656691828186392397636818219768418115327875608706431833042562251394083234074197544373265918724497299537199060538356354665118770227673456657067032715321484596484328858753160900829997228164399252855666630857721141051319074168518832192881791029792074545350858400368176039692869452058595640940063869759069295761880930634892280457058148047264479464178293635576647508655509916946539786180773289272645943677951086979981718452853715465102029329492749245942408398833010346901381461130373399638636007375051769433785684101124395098719290422738613713247056705153810272483858899903485323229391011509440892724831983814560411907273617301839282399392666761700098954389822538250620178313221158233609269960818697220158822757171974213375007657493001724829212371185266758313716515670154124416661435110017389815608689288540441509356647467706767932538992701472291965194173666568269094272557850142166469133863615445010037618969779622396162830031335652445378840141)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [3109849250450833332205639357527,2426626053821199761086676128996,3070360906481564695563203171558,2426626053821199754473500234983,2426626053821199772081792406760,139218959507960259651345849866521241252171026715930,1862187960557325955570474966252091639289120,302253149427737035877078329,1125515939522942001181419469419527270234533695334307163,75532390450214948498434978064759862228497144675134171420218726,11463917096454276215130047655307355739051185533,89526699554870824102723163946077661972602259690972,11463917083825960594120070807167517760431248862,89526699554895416848945595395721196311705566500336,853445555931880627295923901981434556737934617384537822043277651270845590402904197118034677210436773533183]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 32592368287359225857487700616031633653445952736073861608980409889126223229593244575813922585950459827845381993658983841911807944696430433883918503988647160028682771785275537752184228235974941884667527082388630500902416847524110627539941709139441080453706777419095465223984749964631918697150314727463199303345727729625983892531519544968621387799424932888415657860192001633635288691442917121403660000039822661438679330449356016250943114993774587336360487232907018504737001332364607907501907464638475956323707908412144037146792419540268091668192703760241841993398916233459749052774063502014590995425222576899263726885071174853162644460935656068184888207602249448899432181132973717357619793510513303807928812414117026181858384258823034681437609245692414961960887082396800026642948900056756652384945559010938331013182971170241318323504321665634711232967513078952288444369647852315307917763882599715524736460285531778852015167968567438750637424741549313457439045758272390205963555228535197728858776725789523303053677017460500412139733773496744730157700468565042502363967859024021132677253127203931559027037926123249487139822417991174479453167413855824451131213837459948292877899851749255420034635846599026720071065352308197844134312553795352356002811621946252035205137463844827782599639570546613186706924235315026461928613557000259513971095330702849520761251553623610868119688895711382096270129535173555932844419683102831647474539410625564350525317583955649897667964594309449160169221779747392772999384342470752489433156191413688256849080813446829930844745637265844687613075097539314110986007929165257996425129014759305962929553796005069899768831375149937222381165576937395521653199609676598211929754187908228660919234825692746781034858639256721497507954924102721101375489492109836461439745018833303412388264342840947981175834932341010564442979013515262705531715321190444799956021808410164152719071409459025699508984233108769711965640603775795958006464969179371677018416373827482544112083912293444014079807694738522625424393187946837421187350065708479513477463564200668727015366283954906951054316109447625459129203961823305614362673172403266728752041802266369467518583990834244220595648305159714692604083581520542941216812530270573018481434843019191487597853282255216304328632267023603887220712443055023964403588714542910971645811967657930188582524782911334001130470003709686101971520266977720268830949901981922713330834856224077758932958529095471287185989435168631944165523185072441840328888699940268129561484624533766251164601437368934430534540189576167249816635789925075250757018490833981432629136368826080273235115260100071216247948339346197435348331032998488037482234386308552827562612954218728710750525525794801805278308127720764763946379669751957902811727257696058537025148)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2426630890411056758666661156387,19878900825859687911239924665243173,1399403940896723705336922705953065595229735,16994501893061555133213674203275005121015764549,6008062046120679260149927930945292173425141417709118412366,6008035104798515469500122135956215994065649336430495716958,3109852876785516261934466258528,49217823578510169476936430770894377291655273304131894089012878,296214868171548782981240590,76536432392939210477559886682117469039247972223540189245495070,1399403940896723705336036829819395541751610,11463917083825960970478021266315429306421925715,89526699554870824427241735738391700989594410342246,11463949768878412608408145763509305132087957374,9220241552214200349077340534893657410796226855599774586759,11151706603852122872580739431894002909666301845,286549955481165002611775395,11463917083825960970478021266315409509038610389,307865002924350650083136848248462090223489130458198167956405011249365033996137559798795274424707458438815429868640255]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 703534952686542261746294057488129891040038912884294425889454161881316562988871501073576314915337410581682118528470319998891466221768486729529833460600761609379060733806717530145381328902566190669476671124375282518314353047940956471668428939464826312969498532717582325663022153660462018065313961265390737045863526351753768802533423612623733744600435059833435781594806465368006371944710925369734118398311638158973274922929631389870345302237430201698413088971106240516783199751565848312534835572371490436120419141461948426167438781222890780223568688476459000458436078280000814490746892491908094020928439587514793704164426179337983425866272381375147161802716625090398160121780117514049235844959367192659615545045249876129576037512942451357310886059223516687066410561144717916508309945571116355963126333992014104514923036924174745799482664900683801055560100641340358386122118601067291928667111202314993180771516299233395254465404464675318826831087631407530541273774128561096966991450517407951513736955034516895155069850430994708871130796479845743137055305242215673396198168727186384430500577037598568614457330260519831646644356950316129685326752834206174047118678927995869713604797772990142107706398424635028444171138285166002332631310760435811801552834871562304316655967380902383054173575622653868186506680458863696750449973942038312339722170081975882052712963344658679386308997554797955325884326484197835082954740459641548575114478915324890870405260701688047426128188733812047622143958257197143016255339439700468964371750375464006866913984669320521236287006401381005727939767151740479560201227736849277039968926660259775180649654250700277700498922133705261255301356994407922240774913900993452721357393703142543815650241598814935175772226331618528499022357348039234794787198383292912241665465111683070971136760735697421183173648645869406955847939527480866140258819006296544067565562787999250606298503918430522141923090761681923399790069459962432834604705410248421273252242279876169503408947512446625442652387635177200012342417462554592023562735130226635262950524216551795231765943455774101657145728762616913179518364599430872449831562207993384778686691755954040364148873804498926548637672986081382398305062560720322931534759330576732991324394646297249508766699643739977638599786157481550922132703593563586237061780188243359516275299127114794505098327765502679832204870645557584804809867907072559136797680405849915886989771991249012067085937878263222781881973853902214478636682635645463065245220480598852264828934677240274701790851957862293127198570506196553731463642489838808889016350994696916504789275468325348286080546351783053988029316689971590563218312779175724669151481877694637436451626600140730629136739772435559738701802489671355907172232806164853633592675191827241584745952818369924)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [733402722753501790384488512961736794315336270012667983,403192410755026593174978961343762091982211625103184266258184951896,6008035104798604873942034369441599112972093252917189957749,170825676378994592936527933324609378454,16994501893061555133220928938099766470114990244,51428025451392487154406325488808164421003211015045810391832762,10928552191756692385437548077208829692289669496,2426626053821199754488532621689,19878920632903268496869662501034362,162848117824743574640444123744921377147,128623072637311213494309684692780602957933736647036,16771494441076248901798317758706613795394607485,16771494441076248901798317758760628395030796670,139584334917292985380896772287168879331756822157695,2069079638997130601432106063657633259903362,19878920632903268388770071935900035,162848117824743574640660314110631008644,162848117824743574640732389309740145029,13738593094076084154549459777451605172870601094,162848117824743574640444123736330656135,19878920632903268424807666658498952,19878920632903268424807662363531657,19878920632903268424807653773597066,16771494441076248901798317758760663579402885515,162848117824743574640444123746531989900,162848117824743574640372061752836938125,162848117824743574640372048550106683790,162848117824743574640372061744246217103,134469079186634825167124443368820320377619609049488,134469079186634825167124443368820320377626856970641,109623551352009475557661795159601614679055432571282,128623072637311213494309684692780530882747512674707,128623072637311213494309684692780602940341550602644,139584334917292985380896772287168879366949784181141,14273810978840819109946309489831676764448905623,14273810978840819109946309489831670166036961689,14273810978840819109946309489723583774980069787,128623072637311213494309684692485382977568159848860,14273810978840819109946309489831676764449429918,2426626053821199754488532621727,19878920632903268388770067640932768,162848117824743574640660327304770541985,162848117824743574640660327317655706018,162848117824743574640732389311350757795,114738807082667635771384611311786907029514686388644,252573198119766919120112091731576150439,2069079638997130601432106063657628964936106,14006202036458451632247879984990073495776844204,124238567725318504739698653163336792782792582683053,139584334917292985380896772287168501013994960247214,252573198119766919120112115925126928817,252573198119766919120112091721107102132,13738593094076084154549455202659074892901570997,13738593094076084154549457563842316327724702134,6008035104796686666831058396011590630664201984963526449593,17039103383458616379504000375708031454321236411,2069079638997130601431958345504078835931582,89526699554870824102723157901448563899456386259393,1143474871642464136240306358576487459539779689294846402,957899239740735407297987930855023378877388698348476867,1137511580791028558344229763297181924147724446579743174,2069079638997130601432106063589448774244809,114738807082667635771384611311786907029509048490442,9244746505225795095407933755966710455548033522620949256653,2069079638997130601432106063651034311088591,1334051781220715342743330621773352402868688,138853584098627537329437812480912962143131562039761,116931059538663990148680225369583213464132899035603,16949900404658985541668506629278631039874259417,76737299648471583994192229107876692138570882115688062521104858,421299389496146945036387469530983649085420037674871679023094159835,114738807082667636907447137129155131298777610770909,137392082461301288412941781560787287998915879295454,2069079638997130601432106063657624938404320,138853584202078695489108658998303903472047554451941,93547033341369546946619682765751928045918771108326,1334051781220715342743330729872939747301863,63078326272270165001694289694904990910300782606082412322150888,1334051781220715342743330729872939746777577,5122896731380100070942173816339830434535103123778408134930743899937259,16771494441076248901798317758418352624327383532,733402722753501790384650960452600971573304298642102765,733402722753501790383271251469240416797793211951536623,930960841561452204709739296257576719747769712464288249,116931059538663990148680167339815634324432707049979,625353604046387325064439761946665191480621321101441303293813512703]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 451413464139707462975058457579422113359819077597180506715894023674899501424493987191675850469183006172077780890349298918354879376194643792928913103734393447287475886758640635209162526839278923689112148482607516115842476849458406753378561199169694298204050990737839242934285683495291070346092618369352419597025565982539043959796242892831331427188106536574802602058486321775382129256302094108460648787197900646348556940240578109941225860277760215143477518840079238201444490507044104901472800373672826826192760691392236650665640259599312533277419292679152963421275641922786596207989197567368277276135505637025655708088295134988649459343447085044081533355270697558551484177104762804555936679839728915366263980551611365205290567507300559465701096980031527681032912345535659972657996589739196887912681086341779588216918995502985085330198945291965303501501057396643752494496537960851915265768152031361999866412184282089199328204830215010718568152311285829746851865645935565383416789890539387143495642980855013055712749606631122007798337130068890304526438959470886150407824400530383512148822587918489088927021798475827206463858546242775116738076033342752428829041989130895257567501975539011608393939905998992794531632483326042639638784120733062243584009311681881349525307165017219327762382998126200401947167563621828299622059667351574692843471836307861411363612364488717989874229372702422976973304329846658144669648634686986588471239499983741794786362695821936846781947517707086225752522752708952861312657178798656387022642658135263309302308029685028360351225621702059454199253933862052646751969597179440261942476257422300508310522129951772713264776261649133877951488679560942987093054543190254272735278485862291348361443324847201358030772153816159002428058987652678147777580131891843178141944803316481086114538417696310348255339329569912473033275987006480313679937863322190136521563056888295245262712743382286956547396030025854779038655451718526027259418460591677133838524973063957873457644315824636694909167681367948943170413759960230307227096630411172994821604030450043914991961063721346671157074343491306844668222995540642165934658296073116813131312245839009448505023092833285053514289878807597046067556460322484259464776823901660778782760308260452506265863473619764883250021020355138059487665124171843338356273883205541913056439088677674292252389274439618121038115369944197895414811793001592011351475879711985404873547515376606523023028858968151141618478568313742981814276239893498805689067245329842869082851674638168434638161575074239254797024559860820927376528787228914180060299336426635942077178565415518927974722617041359685122107627028592610314219472449524410866457140263553252930394318219175623696040043207733084657593394819359493505150292836393021118630502071753409534494216729748074150378405689071280855052916153195841771528433748395143440297059015412754045277108385406394070256995462603979064151535055714896078951472115309762625895534187764618614015663768368750197508292276559871633611978963252988863396270732244123761439175775880741911691493917876672658046618679377988)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [137760267911531676124851844935760962716460924721686,618773997352378969570724590882980565183234792292749965651594402328,75733233170843026169512731288065077982382277460328255684532761,421298384497825223203497588443328774287584709534454709792675944986,36157798346618735221276,49217823578494457442310772770539704334455381388504624684259870,76737299648471583994192229107876692138571768153878751392487967,733402722753501794372578356540513371218385711928957473,116931059538663990148739656169959126445056979360290,309521167457480726812547621,2535597420047104874873173006886,10928552191756692444869552509487398337188387473,459633710783122,296214868171555405016291987,296214868171590589388380820,296214867847296231845616277,28042365964653166320278,2047301567514190539770302460759821241735832,2047301567514190539770302460724628279712409,2047301567514190539770302208523049146964635,17039103383458616379504000375707996269949147804,1677074352304209491522149770869189452651165,1677074352304209491522149716819393095817887,1677074352304209491522149770869185694030497,302259497341730125392992930,302259497017435767850228387,2047301567514190539770302370685621081135781,2047301567514190539770302460759812651801254,1677074352304209491522149770869189452126888,17039103383458616379504000375708031462911171241,14006202036458451632247880427783988861796702891,14006202036458451632247880427783988863944186541,14006202036458451632247879984954038104640805551,14006202036458451632247880427783988863944710832,17039103383458616379504000375329678508087237297,16949900402664493886930603209451572763565152948,14006202036458451632247880427783988858306812597,296221951396956755513891510,17039103383458616379504000375617838513078655672,2426626053674400432028539443897,229723061982396948007312058,296214868171548782981241531,302253149427737036414409404,186196270744732635642616509,2047301567514190539770302082420060557335230,2047301567514190539770302190537237939804864,309521167709790057816087233,34681896691124915362498,130084574274642116412513382825156803415988200200899,130084574274642116412513382825156803415984173112004,124238567725318504739698624149117085996302328322757,20284836193428419407736799145679558,114738807082667639341336295615822629844634844977864,14006202036458451632247880427783988862602533577,139584334917292985380896771077800247710397840743115,14006202036458451632247880427783988863139502796,374782205314667648484760269,15165840786782044035607741615388944521656982222,10928552191756692444869550295697961109706955473,10928552191756692395351949757300468818205661909,1334051781220299363455551423457731081067222,19879108809466992093511243250293463,372364058473490014717532888,2476109799566707513718729497305,222464046450125795955006170,222460947144871453495024347,222460946856641077342788321,16771494444399968552321137346296973605882256099,1334051781220299363449795354737600108092132,14006202036458451632247880427783988858844011237,379620269830417386161756902,14006202036458451632255142689564879429096102632,14006202036458451632247880427783988858307042025,296214867504958880974592746,2426623635969200184477529889515,10928552191756692385419412714085014564380793581,137392082542969721087964905249638786042053514681070,162848117884216686092292416333140613871,939940307621213272239588384054603712837649636554365680,13783194589790707045032725054691769538854968049,2535552683002224381966991678194,89526699554870824021514304621626081825065644055284,89526699554870824021563823433008868454818921863925,89526699554870824021563804090195754620752127089399,733404549987703399096258023118373362497450281320569592,3070237592653150582284733635321,1334004586811301812880295569822156676094714,2535552680640950998165506448123,19391231570947150864254851308313340,9367346148495066405541043592260196870630251513241774250749,733402722753501790384650772273629726964450504737839870,733402722753501794372578356536886593759541824404249348,921981375501691137180214519022145009599210535982455558,6277835138109434467090615904395469854245924162977536105223,1393952112677739366869100441164483960560392,625343159807509688506310462544639512846401700989512315185759476491,62074259794648185941596846136923927877808865543341343199648524,162848117824779849499483068417118493454,17039103383458616379504000375329608136926419728,17039103383458616815283072720175777276122061587,10928552191756692385435131111679850915873119001,20771614065030016610928158022589212,114738807082667635771374636464406436773431929133853,875220383128350,884016476150559,892812569172768,58145434444992562617121,58735730255351268268834,59326026065709973920547,58736342854866250914596,59326638665224956566309,107115240230,107117271847,3951620676003615913322891598633,108191341354,3991254102435333423181805804332,3832797777406804747994717903662,864225266850608,475121130313705348586363698,106041498419,58293620997097221675828,109265083189,4090301396164705704361229638455,4129915477421837873158001613625,4169529558678970041954773588795,2426584941045363068455133862719,302259496602893468249774912,303471374027863018579811137,10928552191756692444869552657169432920681274179,296214868171548791571962692,89526699554870824508371381411275702887024151223111,10928552191756692444869548819454012256756357962,19878217375360357880636642855705419,89526699554870824021563772656796152959695296617294,137392573224698303210494210065774667859327089335120,939940307621213272239101180393295183007878766193007443,733402722753730477415915992558828652127118079983016790,63078326272270165001688828561684526481436495972917663962749785,9220226582053018415188981177106358085109263222831786416988,9391866083726034948771732202198205582001744206042383440735,6008035104796686666831059369567251605354032474278673275745,62475994305712933510482355935437809668050334395408412166511460,3451276369421843867923089366492747353954617207743009278328228726627173,10928552191756692385438752280625932654800296831,6008050073499266245396545725564017851543819059501084924801,162848117824743574640444040173446945680,733402722753708699344351922845450663571828396969122706,10928552191756692385437548077208838488382692298,3370396529018657437467762701420648497240558872024468624496576911301631]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 3850420372733019933915575777929402574847789754759677300945150811111653545016448654008857162395488342255730179215663290382550944686720922279711570849862086398465027690323909767718048947755009610716022705496912604457962247195918736875250034918707201598850147755053478375890425368247759915185501495358000117766744462968230849324231900563028663808104261151852906658282302902432735567690995901536839412676447799313535920552750183752649982020232332003496782812987204115840411877019586574678587076139331881027748227220177038839713761153344370180263884751893718583651645162839510994198244981665791186702992833158557818616488279947717385947345670677289062922491676076813180388500014619753106826825342165379059457297425262804173088638739695145771563504896527744110991405573357870976996195839429956963284050059494592372435602325528001421906248585833327211397763365390684951711657514425373995365901761157154930111543607828364901214367698593790700245423547797433498419193755235745792258106858770046711942671652027099856920574380499430503794046665703547610372679305461586126280425745047868847620208518003447189347488264821986742380217298317036148399222407889445306399964249308763563569018478046080531359624012683466997867668479376115540609945331643340826090482508560873034831825306579367834054643037850783871396482390450411442630388323185186197690440801979660605401471505673192231766991456719180877996706400798166360827021777020522424229489016303629888262213796260479777604482852201218133569849984899282887254297908027111734967079964378776157475529546138503292469437605455238606315893226729868848232427830377175258352163011316694265158195616796558237681854375433076705375765407997039185401702204059441214378574660757738705863106808896638129524606621397580273933122659660219247503150966615303488094496836287351591099195161745824272088071719478055295356529203111665926852488015402400535994376615765940919546679753409600428446882585778776715746225918660369651937192153539090473442578727718977223966658478429040850633876635034483411629839185634957179024101426685701580472459615759875937705450280837920515343307373538710221381473846251554496568241748070389059143782447204630909309873757796353584927269977420685804078961533208314451322353688889193589665174085076939193840690527379119101578383556631070023734012073980410714258534483918457686047572891942955129375711280908484347424260955055388275435246065331256046933318296694174063651025774126921579103697292671647165125907027228491883498463070016496084409680632796525076491770300344144493733716905907748778618688770578020048883655149805756369658052545352067043691064188767173453695558329957275731510326401441407488481357065031638128372478923456533495878633834225302023601992903527160504142807227084956686694909328091024974372740161644401687352431934385864946111460185383241303237762002063870958429577817970131610264453779268733657217870932154286064313564982587771454237786908000206507378359236960526722705532930348334512608330839820707674007647525317322045860980714216033735051072631157774247105231964372833369600978826230511889519559982582933736865503970880397075632791718423351226530559628378533610434718205093683679799528196444327164332653550849822818779464550868127472974999984689956293066141989021672373209627499443259968696621748827048914926438457441423642749711936547286096112015743239630910601341932409467888605875324380253585016944)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [19878920632903268388726078585101625,89526699554870824508371356021915011594941856668989,139218959507960259651345849866521241245573956951367,17083704873855677625779809549409462751770008912,5122906617062743158759891821894870963240204107631617804357448808029541,2069079638997130601432106063615845644033424,76536432392939208559385444807940451051348335234181012374117800,89526699554870824508371381410833395373615785631164,9318306291187357760613122503222388394291145002435761626565,1334051781220675728662960050309560448015831,9342826219841211982346856055656793340638694972637441908186,253896117003431039227289051,138853584098627533921794928658342170497257312017888,62276402086463983031046811397020491060566940955936142658526696,10928552191759775569206968732135943385917349357,16994501893061555509578880283808361030958636535,49217823578494457442305326258096590997930436789102558378450431]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 2948696420481523120689014948413929081908220369623370550894660934289711286238930545155356828581142462409819498978693168048022852855423614887315767250220761405471153897718953646768557487956895379769296955097300162576645472934558069573772876703173342029349826376727737524984738211971050043051668506464524434413511579266364112076163861554541116464749869439204691874653766165486692867438012175716151607216234440122970678762417933805524554035801550396324849140759837681556641318489910219601852104734049720789909745455229966354136346118921973354272302788459782176397709371214308377299287019712217542191589295656154113069192847179664682987538944985274844721059913918915124843834441609697782793992169598401961475348565143082565465299678272522542677597266076358513075795421885818161687483463393557485651647075940170503720384308328285009706789653374452456475315852271990022678410296203626138817258838285052521864764599935334841473856085219228113233011590159758249070702424678143406061898891201203948334094696855589803745361164502061462509220663708401360995106781223584750761274018961315037033157069457315251297375145173284147281846817096280335724202395038301790044507600006986276450016399312141355461447095659679202430822604735288539779511129356134007786421201873275428403203333740663691156037316115664210770051082789674891052204338115314247625604691150216148209815127637897343416197396696014181269775833818977598370695271236285150753560307906759078860384609948952946487188607526219504900728136961873417179634544425554576786624463296076693098312907432325851369631813564442122078842823591944353148198775183022531006782602203605613655463194669681519383786408058637773006587467633579805575661720637457879689335457238703950842262843181772328971388035352613285355035766386276904593913994774800029129958451476002289938903173976606045400416447682831647933547636890309296349404569227086764014591180206816037348093329790186326698109170222591829937292655415865167190357260256518586780929868289338981225165063867349575243697880813972214890523293105798619114209304817484425354342202979468406545233572813683716921210261502155494950471959967315106909988044364701734906175988224883027982473049978049369458664010130786148702506297216216229836640416988710374991223629996495822787797128270973428419524729766503763067848045073388503215250574774728622481716687505350739822866748314053254696979441306340050607761649352582790400611336970232843351201700169688917681774554111008683480649242719453962737773452774016318883804681188967686308694726527201780693125305216012027056975293455658169385124976733437343872069966557517177543195462542032376922884907127020648798726436663140231569328192383838820820865546121543466827392670728562584766229172661345386175073422964718254819928968901713679820230130877840689220907791720480402758682515639244031479774447059662981956)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2069079638997130601432106063624633146859082,19878920632903268496865258012073722,9220421164555250642199806264832006490592328385444159938302,76536432392939210477358425564005832412448314893488256496099082,6008035104796686666817099554914812875275303469240474885970,9318306291187357760609134413735433064274646302011247517526,2179001770810837549762430787415,63079871108593478168817792440919224605145363643537782804995933,10323623365995380851692210225527971835557627185828243332989,27057784659191217080371614785761579328007653860273943933271301824835379071,1197918894003954265049026947736579106299781,1334051781220675728662074174175892811210703,49217823578510171171934639276625611278644858065745398486982655]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 786106155926678086019091235912813720154400450206911795560099922150124419792417036999865353760077581481447102867601355367485904799234306188797536682613133078054023611723332309208675865788042380320871463469131669900435186267210301832942069200033677418979795429121430536769428553216090058778195415646975019072466091834536402812433927983609294628745020330152083010785282720511272207951076413799426433508827707560114497378967075856953031373110064201764409249817131813673425187202681725110921530084746343374391849330949939144140323637168759812521166583424223422691983700694841181330190640954904005927662433903266485582435594117866571866141066292720632060531320344220507927644326101013022706110971434376325861866087646896177474172339827530119796765563811436133893241866407277765887615573665528244341380989934183011670282764815904460452770254302331453510083489950815548874261757645614344613116014679508551007753076238692086676883190417967772683914369221312423744839539263446874546141691171102930819947142175706184101782689686441227639964680068023715274743311089704436322436089385547445922223672397861445215860306311603006834968796083247743098850132977721671607582898416634576051804057806020462794020173914250686751672464543561791563399386374253645515211209882185119619988251968459210009000256507752572142828615137261372063712726248480689358175260599900347969994778687602336212395206195497571509086322276832882532783508564881223898248586656235564265838092743014584087117642217648565374604865770790381489326231275344950263550325004509686965400995437072930039324989348175530697388547071646897636914435777379851964897589566007868506286622374319360075383900156617157826084101569891481582693319956947658999808842361729217634891803035188486688398610945963410537619789007860495316235854353841921590025700214357326529425845259705590226781889255139574705401739767467382679689204493213361206757520997406291103239103134457914407618782151195604299650386590488563130436083457640112255848468028115202555481721683450437932377846781639072865622532435151914819311005410672946291101948341602901519413087655659463462041587724787822914311086157179339052003421596764185107963198210879597777932029788145540420593338638379810017841226929357499164100766154368443537969182028638905508980306759768325995785878239535340860910290084010038387152759826731332032841802536088509546981777227167987653096590302145599425841565626136418431290381040649498632253257670168491035841909687327537225662439077194785152422771272945874999064425081230123215693627519713860454936274714923896944022709705577651253868034041813479850371936963403457930891991109362628304521808463341000678759109550161374742863396932901564027719227086087367783347863358406924414067914500324593766551577013606454259739114729323150656291513597964173894506646876345126654760676212053284536187691015840629502526724)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [9342826219841211982346191441332081085701017780837233909851,51428025511265095496916471247283525567683427273977616173555870,19878920632903268388726081538679089,16994501893061555133213671841461259738092855616,16771494441076248901798317758418348226280874334,137392082461296631003531793683469806253350574842211,162848117824743574640444048969540493708,1260207930419358014122584048045371146020575802016358806,10928552191759775569199711635245213084260721054,1334051781220299363454517703214867336356341,3120279316776638203005840762542875393058905872605324059988875890728889211390157311]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 2400708614980554936084554307517341433426342186356747253848784158368961319602708488836072267825041069857734716773706147115221202814076023127425101970210258199940588571638343997138193433434436440841758333617164057233679714572208350825608306109151535814034929061050990720235178060159836280754162304628332644644842179969320886434577869664541657480288168232680339299090844446109961701554163523994401535398845613611495760240793839570332788459301383299752389544450440402452093377893845275335401923619839224369700223395990273204532791614664720891641572837318379995238391521425740633236195286857431846631981830472529852906232322333489723663755641350500545798488791138683860031932868194904448779831517548876114571987112718356505757955518728847600904785714083010663194737986724699313769771286315504531042490317942519209267787967906614478267066884304211377566803445076848151475191846160481532597120250433644621392570498763164914816720292435575264609810202123236232905510814518106719211446976257685055083791961707234290523921840380855201518079586510697019699596439067239285323565177181554391561965186935634280813644388465590583170056445187409406096650736338166453344405550544686383414765281909666637387005103262362920791032430137752353629056727723849394698713977045617673624432595166190426275359831869101596387895461001248252315471830350668868013973107895694489235368217455086977775136782091247925631106228775268641709448097595016317849761767696297429997016444854075269976252311738300890739399462679396367427769162550229952536845287701863046876435379659234768151953611766665397594666745119425351215517038535739747645725751518230573803369422741607136478737479918184411160117445492641369374910781328100550165456166394007318458594086992166949290641421750572323181013599230422368726416890048553126560922496006945306684091028777850830937024828463951712399307183305081101962668613654822151364120214659168200746376919549620023390998787902916671821939844038143217390517985625776988368035557798493870770740436899536272729483009386519762428490346812326196572728943175501628816032780559819651059815543213198902042810201009678546033961897905983486119111282838414457670594055854924583033216755466474178704525795882337737119514860259636706852333281837196946189577279861209332868892033724857332331738233587983773607953807967019703513946646035687575041305802615410090057926667936160262896607891077449962344761260857868478083539018043401270477468098518333765921829395263006339018931405204145177383710762761841903356974006002502490148882664204290208070337812194956167137288278167269560943796692082309361747692393065041439426634400135742672676226442066646721864821567321478210533720087154276042801112686731619397885292442891400204747952506476465915172930740541764871255768751585714608349084883327682362801403643820714093090007776718916516840)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [733402722753501790380350554772126855984809716751983133,89526699554870824021038886080581891595308560212512,625354811653166889497057107164901240669521809239507389055518564899,2426584941045795464595553870373,2426584941045795499779925959206,20284727257123847419544352668967513,2426626053821199754483163915088,766337297132499328584761329901142275977684085686362965,89526699554899407859574972748199147208438451692376,49217823578494457397703835860304880836921743585760315539120993,1393954771863937306192054685680561054311267,626986454162958018808972561183354832764844378474628876591915787121,10928552191756692434966028062377054694496002932,89526699554899404532923046625239594289492782965623,89526699554870824021028978932604543846500717749131,6008035104796686699500159218996731064974427078982695314332,1260207930419358043367709613185717041911636645612544932,11419315593428899347835790445072839978610516909,1334051781220299370711615314591478384878510,19878643302902397261646135918289841,10928552191756692434966025110879988506485515189,9342826219841211982342868127963607072512996218017367909320,733402722753501790384650841563208650381876607451063241,1140481716289210447063825202067855644132265376479077348,3138931044100571791392677080442928015234247689172998349812,16949900402664493886937858092967234385510589434,376358526646480526490605787978917704071737692105956688800228055541738726777855]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 4571403710798353421429307226489753871606181511811993385120410866245383584299093268609767938062362581336635963718055445026583464763291966398134579651846393807460242651476986079147443450533861440849352205443256735114817969914540974265053858122754334333715423168568395077525353198412453915052010671000367216395462348869484518665472121024992921918786258004509636967221291308090875097710805140511273699022297003017293257294769714166260429108818771081623652912011171210088063730361526690716773109569710545590281492765998749525615684445606560311872221322078721997161071023518726573570217794622411749053132930407803571313287181843340045584802820166763490200926861148286754033543658549621961316525669916478911837532255945499128903135484416269122781735073096506745284620489390735061957552321448040381899951768597405434190395251861491344332516446077512597699829896388363227387738135029912156089818390302326602482388129790094043629638365788098878809102595689092696496849348515829444555902955476436551477440741250788919501112576063875224397911240478136477098720424919610623983914550038616818454806217604917914607455916721137987267527980342972180741067404183226457552936723049455736624813995224214480022477480968022776028217179431768832247919618867289668501886598768423125015512479701438455352545427481019169345820332494550505006769852145429542853220902141425545306322679137469093847260307311481139728591149806350193527456138270778951874919024763880629507306126280063494747093885036169897956742527967618304574981243153794081048551684580225163117659357541634710951304875035641400352945106424864026764383119249362805470569405980884985125554159620024453825206181774691864799105567499134096393402135067658874876701373079354910983782804094722090206461737461641094877374650524847184303396983516230241671704361215699474258553412704158385226078450476057810757433404984472779403122163704680211508122764761644498760441099745324802260003192875286918824996928374803515746014834707837307741324946041860380728831365147828682708792878005588970623015847291209367972721978870635796672065819198424136818839647432674681422979425152379530604589732328044635945324344601912698617048195750575143371301800517301218590845643928080739920969105749574271580890489393205662861394201252713205247284909749547609547536755774581027057073888997636065602844023650914340782291812542681219884663049379155381085428830733177876936492275983982987624960913444060015878568544018215478926704712776133333957885411700029067479674982986943502204090903536604295489966719204351177859184089135156396066871281806145055228791770203476559747484757695108748749422292079047333656558361305595497456898684239235473596157581338580360852375653770590934833228306675682432157171340314824209953897672786539244377530777354830275541597939728685506432885047443972783196852354059247163176906282655729975096849861341)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1140481716289210447063825202067855201392393208940389471,9342826219841211982346856055339877063509012854397685621881,89526699554870824508371343932804353359248089932924,18421749585767515014279214908612229867692024957,296213982061104787002188927,19878583837047304182057751604061312,628631958720279202560640533063165989603361101954196746657638802566,14006202036458451632247880427783988863139177608,14006202036458451632247880427783988858843686026,7626431214071416460981519295295983957646645009595065361555,626986454162957996518440962390875623754309647391480753430255821982,6008035104796686666795831744693263203932359218268052841632,89526699587579804037290988276452594651555102155943,296213982061254320583566505,11419315593428899912413823448836678069161485485,733402722753501793707964299191874700209326145577870514,9220226576571940873677523679516609678546129710687298970823,20284727257123404697686583639729352,137392082461296631003581340305901792141777112065236,2047301567514259940578666054543391659320536,2535567194835038740928753788121,41525220035057160737724705965744151823607614993491602667516994909967672543,155295477518600191751526946181985459043303324542176,1361292315801578669967525495975036510201060,10928552191761723056886869751914754452242490599,733402722753703254826562317441852750268446294007538938,296221064962414111569995082,10928552191756692444869552509541430537600558567,921134988644287470510956701160,75532365915310652385069996661401282306190157767371534741726703,42188542668181083389145640712520188855306540218381076893009801653377492464,231611236259291582064246861560816145283918492760478127181976241066876899059199]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 33050579182118374588270936859575743085900003750419230919297439040225082315952985762454881878033035428723288198452408392557875566614706204256435781281821970887211469263168461431181630115983805629454952319959889849305803016003793199688830377611468590899047644090586473400185077451773146807733701688549853406036386029279508769196743565340611522731882094451195411785912927919159260978755014758507745574300574720863027725732275477601585578587709334766009720753760823534282619156095719869118726373876750920092203639948931704836035596709954573804105406882237709500878703366829457315143585264263902031194417357580083606802279209071092670211268439855117708231894076274680008749369872680160728107846350628834594080322681469920931559082809687230967369595881137665773568337239775021143054204014971278370666809004399926619978519140551485488867791073411554851404334314249037100700201602387661461750861228731394901190487213675843925290212671148713810228550158641016631718359792021470712713619820503634597673663663481056618546556444651861028485545195610159462872419869079752476156561459825334824218660351772681136316817324495551556135129653710883937707523928662724621082945610289848728599712006150152066276669035998823672375055446345903422018666004511185368618016023019025067348985120405186686781587195629751853385208934565970936239436977169090313393242281629217031177548830957575761313447805601556500462171082560710322716511782538667959803772257166919129392130725226862320440583167102748541858722012403609052960912723215771229899430577044833460983691488500662964240835088785659400550186660256784485379983204679448025185707065322550550269015605666884359506452066878358189137346060353684974158454726596962313901721538439050794811686125821183265561480065158818415880092153570254493623919393402960833787303805571072421944903690804353815362877673325571471236020705930814554417708951232073185886730240166966550852335581854449463258951920496378723035545425256272527083404075802918335135791310090637297987614618957674552564918494351166916798978443379355904658904270338797031581806272420752020877638084714713810137635425373021522925493297609665721476368554099398116032168578855352346457983771879500549792388520306471805903009154768774452068254497425748520885485049439868905236904869938882770802833641829368662470598677046069865826439563267551186366824527778933607194876640865880189170871014202232269195051030247947087741041955447445816350640990205810896334661658864275966117190622280886556045506423067037063610455327852086857519884285596018876383027909600642891388245586066324938685082351911632034525633325992804384767057558011627490861325900683628000429469489392910635911710539274179947314056104184291309190139967639984952243957682021642806387700414410608619558738075498978896030737022953962850909833668140468997735531574793947224048886893016707746423874522181)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [10323623365995380851692210225686431788249058420446014629508,691161131898485032162529362000345876700173962962667714910306592397,5122906617062743158759891821894870963240204107631617804357449613797006,1334051781220299370711615296574881657448154,2178967920002462595029283006205,1334051781220299369502689603087431670359812,51428025505272207676218300925420115027197566271656253667862279,1334051781220299363456731997061852570511198,1334051781220299363452746761733998621157220,16816095931473310148081386538055987006084409234,170161062103702011265764448398919722900,137392082461296631003531819079176988187711258683382,231611236448024385425887421851321021275057765293663774755954096651157225793535]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 7878578105116017364627218755848970746121729220241788453806075820269710278626317719371450971867554498356568976414950568113403666008151895285175979343891286315886607920264452814397506747004354641311647010893892351807556136356719534481291628830148676722559573900823222281274498114115382977362041773268928844070040339586879485372601034442373792984519689181621929627077123594581814372109553500238259829936670955308463005829634467741146515806022733923409175277242970753855456381237546843411931251598300264678925456136425239411408010725884881991802715183781451899986329637673355716436442422035902861984675174418314471119790631124195400001207158001730202761357821285649804287872874388588678539891702671735023756363119000493385710550822404681725634052849497670507641640328087447953982754786509976102275626593026137211873460377781552887213232403094990766281549486828908772655552092579766145712020729419148292019157002035535220146826593486276632496730757934878554590226874636056633909540293224495842153602842389252922249918242569969817035669492571771443401829784655631913815959427057900510951837093852702152248278503595693164576091619372809980291980985621028579649532620958698302677078848324930843718774266620811941688526590181325354406827599569979006028379061902718888999449398373787812277508277060711842014850495657773909446259555706274067324572557599245378964855273942744663608807238774582229491060419967835931653600811511976743458825342792378426455757202965745441581733506457781568621006002711516110938501964993048031503431910650076001741906640115146936452308061043846198974980792819299713197656589505611689552992036638353635720670249668262479277416002603460084790765726824199271276447243014796436465763951873336536462026357589367854135499625269095087053350399246033057555375555084839489504023606783684009720003851525710939040063371402588420912401716276287264855865923709793338984759715503981929970283901396815479717536394456375690809052766202475928078312694620534859122031875286160651986763724482405533051164550448080026429023173009942345862473702782173534809406919322600321473452559600690972457357303111238764170420531792188382695504017500146265767071428125932666443837959717864536795647914901952830527790069818942547745740228483323607464353656410745979494492346755149943617367168640172500611724574916188531516492481991071625512514872976948406186377677852535589421436871386619470218479565978004366833746745489146368901874049002132375943996886350688124872278232410629175398632468103771591847592304072260395274070504752981343081286893965312180563239362878541235336483412537045757721076316689461355982579359013986658465890810030472321488896572330733608155142423017795347702629051792718177128517187916792836221714962101125391631036600966209828125240170046864371812445953609862764024232850810516560346330746254)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [75532365915310652384895752812973157730364291225595523143985186,93547033341369546459762624115597573524795102816383,10928552191756692395351949757552698984641259714,19878920632903268388759065545337299,19878643302902397261646136992295382,9343218333057981422553664896977722449810042756188660754918,112546554626671281394069155159531320519452054350312,628631958769343030325780315268523504875382677830556277729088170479,625340950047061381608834452861378856050099674361060960307464825335,16949900402664494025611320566600295176002529786,9367346148495066438232743157244503350658742236959586576891,421298384546871069014254432407818121109922743148316290997739514367]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 639203617124649132560039260372112277912825194226755569560267283125721388366612271930005330823935319495764035463087867057590336899214700557579548588956835582712109260971430764373371638508659417145829221051220555700559270496531524858696978987664583760105248948538607537752647476940017314011906441526718224276252510179678314062418114383050161992669748034477553740302957128905815935343514865736308858346057765227844589681994933011404107116774850925019249556091646815264409099434688740294675441521679611513057990051071863300636993480507819293354444927570120647933880495250136942028680916567227160574092625807235279555930244170065438751305979159413925715908236084187086628113317767371136736087525880645401630618119455870429926919793737913533880888036948071785585248686118533060489812168315349629199845424237344242777184608131757011260441214473830430162545394995626562836031721467792459678187975413904155572836860984389944381234792496443650657600747171736357014139130315106556279497926017805381766271693678578216615490567956464459024364584426729765081351122471332536897093591118613564558613610693617087194224316236730056475527153010883482901452050419986464982007737771346866058622514070675244099674299750070379331547654564096324892776305678093490608022682914485677492144534685860006765659014552920173661436365218433000079447754415548158193960239356939114777922748400949100989319397869438724784600971730850049109316842964006903065276139423296051502160745280529350283804910361727170081602461919451539456304388682888881158186170473108713141172203603163037300587742396954068304050651882231407713399667545485849611812945682089624701913289575961753354198213104869587605855941309276739313726907131572934337977283437807494139034998249376359503839479444912993533998153995869348535435192299288865145210562310155010404277930996645950449734180948175052183758121748044932503444114194727122143089926306988112676476805537406461899393269803708746132031702571058524516424794303715909316691886629460222268188926780175863253327508585122120978494905143823767388065730748668470952149789807529794992574860327384783605816495964905735775246281815476588115979765207350489655103216030780930191224739948149845577373342767971884069072829274381529354728720886499460563403990635832287920573355153046994207568577637959336558785394589673497170028880422932888459821343123893830028782604771247742023205627889768394912250732491569989399543961410211443518289661682336557476380417018513199238148670429466302039954148530681736415268577965306147704903934872361810869320382012143563080186458241665918610983361845848619967169886155919143119412054112621361288966955532893462860345983070577690795653633533239454868804927701828162029977986043321948493858459129651141690199747754979438445218358066714145563443656028735995614610044)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [162848117824743575526320226622475266982,1125515939522942001181338339806507189981013163969801146,36157798346616587676603,89526699554870824427241735738244036962813163760587,733402722753501791049508367077019928317679258220293118,70457441020779261800796205010503003135]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 4981641838406250537140292870036156873905097776558929790432137591971600082306031337643164971710000230258884568641438854237584550559036313142765813171302365793134605430691453465791761609771968370793567107873996809571686328538375155423149102672167598606916312150780738133976840313669076121339691155593928139880141585655261616691373936916410752668765935403993343237733987839030584021702748150216684853935154972110766141402228887278857019906456950124777856187659291507882652515223064373401465889030797214761889182590672140528905716487182287903193423537479878559231565493193718582751301851744113419766460640536443729756758839097925452713030110155117668959058713641969721050434082294996977678778012742369580912594779733293081884153444782248957976654581588880914723253996525494356513055213465808440855880264094902303029133673389505604170705709846380292632698994133336018968966990604049111731840936869609181871440891985998112100009107813926728446144910079061260266595185909764761489373610045366610407293395847456176838062361542358117575951254155068574182856115280771075095807347982952744236820270374457584927215237907698514293359866111669874926866222035840884308781538443273365817497697363158957931028823628640360921627196409402864878340414582965162484161212041077208152676414619363719971281580492379978622483704586588209228802417931911040575223260511326263839667295863886554108555460062106287829536908626448242726011201042308424866368844331595359953177612440621942504014503165999412914096671583918984358202816286534768347795383841184538731898002137184457340221354983542203398801314245192319060632417398092122035866206801672441861965325844770481281780358620501161795757422061358514257182541470476032551478247619181636827468726371171541470912632717056426931259299143730877879094967740490362675948580541317730796963838475301947235564958266435459096000721168029764975451254445295822847089235484872138264635916434425466513358044599073438206452744778979757720134809107948266351574352131670082603901005404329996635088153233071676336781425151776908376277293414112702222302663286669980760835471768179358888410845019389840648403042142437532138397642583857310950819954259839180976966643076435449736377495108223528561694226917939067439722928170116306333253029967466151599010419978886152805625403982333373890129403055659520086330455940005916004717346829199518176613625923853014335685900130059091126097195185749265069894535224806263591054947793048488755046231852623607253777916823303330988148451082894645757745412817261980232791327749379754624323946103777943969934419606671780374615891427880674805774484766788789681398482882929566726103474934376640811788097426691208352074404476985214815285781571041046510810493532150167918036117838118088840186636673099966585649604584)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [162848117824743575378746289439383415953,19878920632903268388759066350644449,2426592200209298104054631591202,19878920632903268496865262038609390,8337509145033189125391341533295635924003975960752465571317,308504420518446876725494370225170756199539489984986851583117924631099567697407]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 265355661719586231312075328301404658276049240784997669837178771278857680640690803494416812014008505099340560963109019753799675063595894959455173220427164512715465233400684124235896259385627984796954625475775987908461708401903709475935276718175621356091049016831170231863095441639600019877495337494016681831639046381264489744295278769111229826106852244142439527041754827467515751217994513869992456638789216696235428973091144409617234955667948613773153230309456342581031147154217365099365186648369433549905259020031406978020941583780431953557384988927171533664851517519187308880339078579228225016809670073362036707189543242883400123409565440671990392681623146334132154871691043019959618305173447013908660958344274471145295376328620035334470393751527039487719944402423417531862180633713609956920078242794446112690877045888031470430786770951407609525159541246273912459977407672319330576748619954186940787613219487762170364966112055143797745727573021361508476090796168741921346291865812222758189754953648944508143633710729155315523366408376433000246242480300891606335450569628167411986625031316385535682664227280796074589174430548755455249701900448470166181612881695784647428938468501633523878283149965330133245632405047560845545395981456625162519826573749319577094511506861034606063605540975694601139448960053035789682239469721349362873852293350404103463030829153410746967513548458560923912192522433377346787301420488420025499422680391815817455585365248501214860851631962645248047767720882687016652484269542771138665096141189600017665896310418639516168940520129334478987814712532854150301801079383969118107957594983288455129732296725960590911022628374621637009551299362863805782442274946939098968342226583959563227624150371062586199769954270718491915363832164024321237981880267522316525246624996874556903146259412484579280955451669792361931028953170120506217296758513011358653406808576183576920079742419885164817130478788549498898151112598436280586166626142937456751055671164058157256492327542077290368760727541228800528316811527020519142189011583946277993808597826090153596224028361858158611591504185939916549237198615317873870320127767136649984887135164212136543967227695501852900043826946823816767182738969294986506503812784331658753666984547673673588943478877265297988509992697888812261285325371984251000960093254456069598021953583002553433246319931625154256819149575167940253104570053782259246386623593058891755621095964671731428152173509547421145861184841193951724411081049297230090070188077697795524362833464687249451287953632970162820869589793810841785843824348848690753772512491011726575548256837971628036716237501058223128605824941344367670676615887539092650881489375978785905806410708910670250642565939732923656798515051720191222731217199282853781340712378037409157023239127369902990482347781)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2426626053821199754487190449727,2198811229291042806251004063482,2426626053821199767683745902458,162848117824743574640498103160722354137,16771494441076248941443831529636334573941616605,1334051781220665825141759945176886729994207,11419315593428899912413823448836678053323567073,6277835138109434499757723128805605873519827035869192548334,162848117824743574639849562823610822644,49217823578510171127333148879483027382023289003187883134578678,137392082461296634086715573987408174612739662737407]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 50556522283279987984479744772458271321594262775507854511473288960973731396013275418177898155183787196140798421784422506661172094315857311014180527122308380249485545352502558728083904230193147859140236594546611502296807929171454208057514376346178727407954540319022176130626012880770669121544845583070425160340604885409955033899606612366915527100244593775724091265000937693632517635529444231379020958612761184056976347543047513918753699854365779680033158998318189277173833339035007859608098168226396265306284860951636731178522130977054982783857169991040556526710224346274947635547190155679148551138240266552088582895945316433106211671570846516995995980112150453453428834960852805488738085492742374054212607376634179333809219091264727395084512131405016170391435032871269805854171786312500045937189941260496319885793560616930702885437991966374533272521341917695535605728743948252181687505365103598845135087074341569566163568665321405656636016012071490548273385135820212060039041660122299990743736774146201739583540811486361484679563570127259458817685041380527869018005975911900969836133659470923335264032930967256575049184231804818015607781889079938780222348827650821100170329170900941346495649052344940309143211893598191838320498832858820670365707964987928624411847826095526594344197719001154474809737572259557627564678735880214804720645946218992679583996948173740277085862826571251576908696388564685282810951641315870915185222560840811344160654041522788264756274875547136237745670063497794157133420873817027832959535841428306941569313615750591212529200451808927670184855780722164070989560272155028635114754871252264673023571761561170186949311784162612581593362948819452971079517402852865238317295872329824629889300063289010270889818656257574419502850804376818799793798746887310352069937822852002753488075857911989264552914970142379940745746879759345607255577177250080260357824360877006875168291162315597393800216182958005417239646561804354903313334318085073178988656331764240040742913456824250325312564344692440884404551528890123901197902372746137017321359362626882809351283387775030658665051812084057264076747705577583059433846543835286816667102897020335810896975028461102013914633722066357119657171273948423280616907027287000076347642838167334432183356198394906954877919863785753241860646573327379752255952320777469480146108169339301198845429491411768190289578931244824594666540980562925093185632172713891940402805301942472351035434235325480530884706243446753572360193975410425407933320132947521088031520072396547527284278575728090118984777402664531790203078227477439245039001581950380429336026215976217607721358290196631421455499424642378153237546764856518988203405525575299906099372392611197436599335196865764190292880677360153752742139405025292573905576171068484264839355175562327538589896143236299724535765)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2426626053821199754474305548520,2426626053821199754483969225086,2426626053821199754471889629618,2426626053821199754472963371477,30507170669945933517371137286697439,12683922462322318993810203436696842402882556360827065902222641845009176813107002795803501457764863]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 909231657986921875357982513727598410054499458231045537535516826457996470225064578718693330977813055878886615156498317254935034294722752616189391486613928842855479701593586739931763033356882591199985869519569972302450184468763231434868621383422033857521159450295968830105411544182927206442763023872301708566250729625137095634527597604551512579703492298885776896876018968589012894782406755745636167309516800023226327289931592245123042603939290946842583974877886236250628150326784442630433353630276369729880709357166396214174337235743862905317547369400953993237468686326275650409935033937678812673877901367209455841152356053098081440262947770986763490610657751763681687736265974697912470393802783725512607433698478942499318474221516721818659905535566453790282278151887482854819278356367244586825351127222141936173611422328318487509665982951569124053742534912611072533820502037806058865028682424569580467678700422559407931808409774070041922022550739459747775463241960885151211158537851039808608737455774081214689749164629756832687275613554700190441569029570282034679053020682346860538912538940969487960529752189881993669706957505343959419668946078792286607125604155652414910961370964597205636850337794983151234459266411791743436006640913645078834925469012397996750542278847157381762907972314020938657814687594228094663335203830728313445096636940252079569131885244616884456788578921654400345517569066572096509901222067739032163091751592280005889726112295687731294324782636430469227142404224926483170083709809314658411638394308418097057134489390384221660216419890411606961657065086958687856770924942930727643244591681932548339214849659975912807275321273717930623913023153494953572958397849964375658964073150285147727355691567484429187400808473891457873863663629110445828589337027449534728110586935941041845006821182710687804981235614344917030653743513699044775655330824081890818218067163889176730191713385774874078652893469791700114062596177828492195551751284007777312782092559973564751434631265096720008004856619516031422575431320313429138102954855588507079473108680546407842373237475654625307052057129064088335663063748044382497785933695516012877228675877643554783648724352527692659975960223281473038434304354445304855442539677802602161409354208127867178039519180028200697015359123450800066268914231720140748472999301410800093978299488547455853480810556623656436766431692463679201879477366380850538287019699924620999001969479765833527108487757947768388328720832308458438896626293898703403611751963786520032999970683379408346964746246328089203843069778929533692970643667489310251086728380895431676997866819948149174415639335809589130245217862833552806487862204907778175245613299738440446305723987871719562910969734727699647731207725810539301214444710379481)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [296219000710595673153270342]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 71 s49 29184 (Replay.Compact.unpack 71 29184 2038275820605612233632905986547449427491054620142642040523922199178433402017698655229060974100658816254724162333761716449611947544744893696777575148771556044347078065616813068333057318242928310307458917600649240062907355697165592397936639091065534850607008042887187626914844757442135022050880413076927056950673308071586122358691545417048812702296885105916874449400056866621)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 56539106495802969778215472857778878387965265457285041619719231533819625472 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29254
  rw [show get s50 29254 = 56539106495802969778215472857778878387965265457285041619719231533819625472 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have bit2 : assign z 73 = true := by
    have eq : assign z 73 = true ↔ Seen z 8 1 := cell (x:=8) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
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
  have choices : ∀ i : Nat, (56539106495802969778215472857778878387965265457285041619719231533819625472 : Nat).testBit i → i=53 ∨ i=121 ∨ i=147 ∨ i=210 ∨ i=218 ∨ i=245 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (56539106495802969778215472857778878387965265457285041619719231533819625472 : Nat) < 2^k := lt_of_lt_of_le (show (56539106495802969778215472857778878387965265457285041619719231533819625472 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (56539106495802969778215472857778878387965265457285041619719231533819625472 : Nat).testBit i.val → i.val=53 ∨ i.val=121 ∨ i.val=147 ∨ i.val=210 ∨ i.val=218 ∨ i.val=245 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
