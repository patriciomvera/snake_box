import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
def a0 : List Nat := [43759800321,6711447555,19596349444,11006676997,41075380231,45370347528,53960282121,45370609674,53960544267,53961068556,72572331331598,178125447532559,107760998453264,178129742630929,178134037598226,354081671974931,389266044063764,459634788241429,459643378241558,50583172648983,59379265671192,182524567982105,59379802542106,182526178594843,332092513292316,340889143185437,464034445496350,464035519238175,54981756096544,72574479077409,195719781388322,72574479011875,125351037145124,195719781322789,125353184759846,195721928937511,195728371388456,354083819720745,406860377853994,477229122031659,406862525403180,477231269580845,477237712031790,85771840229423,94567933251632,94568470122545,217714846175282,499223113076787,90170423676980,125355332702261,230908448968758,107763146592311,125355332636728,230908448903225,125357480251450,230910596517947,230912744001596,406864673345597,512417789612094,406866820894783,512419937161280,512422084644929,178140481818690,178140481753155,230917039886404,230919187501125,230921334984774,442057099481159,459649822462024,477242008440905,512426380529738,477244156055627,512428528144460,512430675628109,24430153806,24430219343,28725579856,63089053777,63089119314,178141555494995,204530908565588,178141553659989,239718501879894,204529832726615,521224621297752,459650894303321,521223547293786,521227842523227,178142092431452,208928955142237,244113327231070,178142090596447,208928418009184,244117085327457,525622667874402,459651431239779,490437758652516,525622130741349,490437756817510,208932176760935,204533591281768,208931639627881,208931637792874,200133397287019,490441517404268,486042933760109,490440980271214,552014705430639,490440978436208,244120844341361,239722260697202,239722258862195,244120305373300,525630184984693,31947657334,33021399159,31410196600,31409672313,31408623738,33021464699,31947067516,31946543229,31945494654,33020809343,33020285056,33019236481,26577834114,26576785539,22281818244,3664450022650534889795930886277,66311590022,67385331847,65774129288,65773605001,65772556426,67385397387,66311000204,66310475917,66309427342,67384742031,67384217744,67383169169,60941766802,56645750931,274910391472276,266113224183957,266113223659670,266113222611095,274909317206168,274909316681881,274909315633306,257312834621595,257308539654300,556419732115613,547622564827294,547622564303007,547622563254432,556418657849505,556418656276642,538822176313507,538822175264932,538817880297637,279308438048934,266113761120423,266113760596136,266113759547561,279307900653738,279307900129451,279307899080876,261711419117741,261711418069166,261707123101871,560817241297073,560817240772786,560817239724211,543220759761076,543220758712501,279309511921846,274910928015543,274910927491256,274910926442681,279308974526650,279308974002363,279308972953788,270508584964285,270504289996990,560818852565183,556420268134592,556420267086017,560818315169986,560818314645699,560818313597124,552013630640325,48592687308,49129558227,3801304193355780312,393657645306076,27008753821368175268064,4089534573802983653,50203300076,3723878398533872721526152499438,279293596153926505996030199,472847183614200,2535602259293131206188419682553,3477194577923674362,31583672470044662272252,3477194576313061629,113022570750,35568925878272918294786,34388334222364423721222,75975725320,1851213178413910845215441182785897046577426,3070233960267881539989504987413,103893209366,71143887127,124232813446966944188149453422171183266167672803617,36749391391605304529188,567357127332136,43491332396,38960820608334628917550,3603249178610241840,39551188449896945848626,3675315566593610036,39846372388271364215094,39846372423455736303928,3711313577287061818,333671200563628255853744443,333675922930111125498958140,336089347386791491111817533,336094069753274360757031230,336094070185619924984598847,26861305980577678692672,31583672463447323906369,31584104809011551473986,340930363327552033328271683,340930363831955191593767236,353021097515452191936155973,355439244338615427194229062,355439244482730615270084935,33945143970446965805384,120960507810122,129756600832331,116561923903820,116561923379533,129757137703246,120959970414927,120959969890640,129756063437137,129756062912850,47815762246051203027284,3819501138447864150,48110657954049469682008,3855534333513404762,4143764709665116508,48701314078768254816607,191337842970976,200133935993185,186939257491810,200134472864099,191337304002916,408630210234900743977505125,472847183614310,481643276636519,468448598135144,472846644646249,226526510551402,235322603573611,222127925072236,226525971583341,427975384820241810414702958,508035851194735,503637265715568,508035312226673,4305826106662457715,35273327472379380404597,3070233959382329738058779529591,113023684984,3644649027093734715112788857211,295012141214655439283818876,114095001981,88860627326,128159419940173982030434688,128152926073697919178445188,128152926073697920520622469,104429883782,398962198239209832510427528,111413268873,102821106058,110876397971,25151356629110853607109273890820500,113021522325,5263591170488516853157416240474555842886439322,36749967911727208599964,110339461533,3793203041324257920268678074783,2535573241088459279214689882528,35569376273417611514274,87048562582899218348249508,3070233959825051595829419381157,4341894499788001702,115170054568,3793190947490656690368984846762,27747505066844585657975383476113835,58441194949686898069932,25151356648453666738968737533628845,309518217906306064357265839,83493556657,273243506459279984385659315,110874169780,33207904797208590684598,287752387290192794472386999,111947911608,107115024825,29045579300823467150449069700649402,29045668442177702254745893687464379,30830530399284500837764649860338108,273836627023861848109543811804695269827,149815024779071211435846041416216009612302814351820,102822547918,642530209001119204771914347996292357755343,4630248025539219920,102823137746,3793203040733890052310565654995,696978715322273219143025261026268733772247,85080409585238431989793608843868180957,111950074336,102286004705,295012731618618159744029154,30506011840789780536677430304969187,111413072356,102286266853,696982703330828670541331043375582245818857,81092076481532481588218929402447565290,101210362347,1010230405321830141081739137520,3855347386736611825,3477185746129523186,3477185747471667700,4449694986146386424,3070233965875637697401241178617,139590177222473227047883006925876923121614013043195,1143522737114644324229914706305406800746809369580769791]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9704972085570418747834269640977626641576693826944817824871716306606491248875178734570513402921898711477482236183082596510063695990446776187303844822544604974068606166574081177301706784321233603718100724772353485805789178138750490216448601909444705071878448091974932327078516360472075421717110380183964313950881644764876019600873508401404424746201132030535825191186225760896191723214141273933973084108111871586126203360538817484426495164779538365766323540959402822718258305051058083589293258142254529224376747499667827829507473111377383071560823774662563093619640438284823004585305070688246225543142417685928208178713620867974251509674807168782047612826024045088863027876753588196863933871023638557975774836375162168695975022515833496481827666710501851508604991111973357610851483369085622851719130682578583150509827857476573193891363725595723539079336585333469854826716324608751768139975549821156863955598896852221566702987673138359594955826061709911458056541562434638107993299975982761032306184216223934191065177747612528070319150853912948635797540238117866810288957678669487585986412288755126323298557372484213673956292801134670172379176963997250889033026601581954359392537177210670659068448434474458569877331573381408056807018911555202300070974957264568610404996776311961344111108933333792555485431414785173574326146413807909533668938608960405874761086790580603546784396747963037296139386972076025821572697714213870666780983404350533750895873676264601308879691871209637614754443899681129878490734295975534000964524477633469216089538963858538379613343367052929765698776214575699582896528642285718576851391339376448234221456136562867774752993517793113260878886013917516024833947328608629253626365032946694269959715231937163624994614974555281031423086753448626599698010150787560884394873391953706993514072073260187423222341631003429546834516238424972647264916505578519234063158041155416690172281083900135021145620539131374057894867832668364970799772387547608826295189849341247348798564439533820975324719824219112896646624852729246068735852270808335044200698769606348112299691299764982039226056657335486211913752077209213340203918959060265200147458039046920866323944718428679163563075861265743426850745038405699917876021916602418260556784555743686926202448713021756784795710007400605331553936744805237018019746212929721016870778608378451196835575880744553296322574047476847838619265796921651653440185290879141222486335452027737362475669892852020664214994341024884739342981524359828353774391089011891161605273416450897897257937594875257946284959541040251654515305211257001633360977563166953011181804689473842673014621963078784602294978052400481455048031179501268253186952560559905189029893271368373007283161887409347528446911704964424175911240610283214399124983000963378767935216632382338271526416336718167242561228577911817390545695684313606045484761583476836621157591652888572460645814285737474189729187678791038228259593203274248215694209782700452838059158558093481763075925605725800045651867039726519495016961934084425039557332497594153412894355942832703833882334233570326595358874121808033565350097921457110054144329372305742786765915637601555311275340721782170572565742161370103785175069034456003941237396953519144343425069343197511568796456738642978661998982521098902965200967267614246985813168957422507441516922200937739400787175068949807047544801831143589011018862100538232367998847189305333492937721724634927804375586824357410117705324340106324961901398374392154851960294381620255966221378248416041804574240395253557215803765487353505616396552106087857845221464502725830655784192502000580651774788619907178325479815967708129846743017066723784658018464689474131600392236662144126214189921930938225563720612421098344700048090914987649097128397778944948293018128660151857185007258669802274432538301216153516019193842281567792801562662992330027342502788026603056913351442554046443177712013431793489900691360339737588266477799217297212212439642844357817346980341149038174804892170691272610628175256598384310953670237340714273266118887800120000255547809697074841335754563291687711944478705629842383919092635117190399452195697467629343080450)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [85080734143412216745472401551610253846,110873252376,96378524186,3080137487223749159026731192859,691532202473600847616202951691865775641119,110874038816,113021456930,110875087395,696978715322273234860389243648972665885220,3525793483219698923553518916133,28883389355890008686047255474606630,2535592586410600569467410289198,3477185776999666223,3783443398825456104031044735536,112486945329,103895568946,3837508939079094835,20040258774735867804634979870609972,84567364150,30830530399284500837764638853993015,25475914766627096899847914417197624,3477198975970775609,3260933824142250554,85080409585238428742427960376222749245,3070237594866759871129879515710,3545602941995052142389607207487,60064508428173338612289,38223563444901229498946,25151406184192814905302504451314244,3070233965875691740596769231430,36601673306234560221768,1393966071762393394328129310760309329760843,4558067285122486860,1344880330191684417801121313325089421234772,3477194560209850968,18554916987880809282425836801972385876824101469,3733781919733707576651456385630,696982703330828670541331331641142769619552,2436553755751270367225032512111,3296991211688792688,11419206705730752361392077793995639194311725685,696982703330828670541331277584759812526728,3545662180540912968527198098057,168831915732862107413519435670656062093,268409573888073368427500174,57850538824968112935567,30506011840789780536587258002903696,454574852247070194982982292,273243949181137753415455381,30506833864409265594847409922118299,268409573888082166668006044,4035695889584263838,253892933046530587658666920029402665631,939964052963605136430976316860694142766222832213168805,30992789678531565876414271964287655,167502200899823163720376013073421570779,11240915090981818735418357318105210205590655716,10973224405721326509803093583754330665767047915,472846645138156,1148921556562015506935471584150734123176687,304684728561435145441514224,114741705684033830130734413679283952974391093236465,7700185565362701071477117840137249236778696047355537822456,3405132568125412216,17039816676437517644201890550110716361097057150,104432243658,77102686681517415929936696022391853396699338642402,110337496035,102821303268,85080896363065286210804340662056948714,139948193723491756836890057722586092764006592680950,2991065041759606170366187475959,36601799413621734380537,115708040186,3179184781248341435964895007740,4161728521779614717,4149803517555138850112056857599]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10408936875655818452272108474498768533158800168101976668208241239497116544980858995740924430331082861205206568008230998111378282462349951146193292617747175937276402158962499436291917871098467124650874002453370984223056771745877561036345615896855681483888375698467692933257397907848665539506010155349415953018736751243299960176553250720169812273237727727864913764102857245625419542985301135140248992167621723950994834849123286783517241860768486629636494485553778803930420396524434940129865569820058673436709627004118414784891516102172653613737195653131052324477376670104710104926077812538355438582981846213726312107256948798069767874624601912211087797742457548223779164359618138479466704770650521335567574496888761220012075697030363128296365798469687207393399998397323680763630045248501856315572732371584092937239294914758800631659640374467211280643675070694310624881930354651968189408661434830114296226267413087506219659737063297179540941911997308796784818698940217363643370155741936386298401740215960990739206719697626799396204633791121980448161022022417553951999017003021022754715764760469720304658896475516161186558699473703782802999801495549262296248531601594626292030389228938681424322370681404136527947530372516544875010284905759478427026646566178307362262313366327677662985657754120513706657771599290511525975059805345638763186238207313852455818813239951625194271933627536660123072717226721204904740374071978895643964993796161723497296906402670126596280012102664649334136624019248545823694363723282439645532332483819384197078984896385851699836668210509540244431999631605032736090563949733064492599310515098228275211653670005139676182189670603132465064105770738702189080055913057323521066611388526683211973311246530568332363556597843688809886099219311291920379998306672874208000603638176607926041256589207497359067262206988604268045903588958834979688716377938280323896648112381492716159332977800285836779605619444638841790775254052279938350287872124249432628924333214690806537452926625720832821883150460676371099954949007492729804299325286372727737710247239153677965819475867815843263253232149820568139989311410986718452110920782101700954055872568047446930102333076460741473932727409736548337050452389054206990921379421506912996941269729803965538445332912002032363291943041881916026483437079437520731826644787744848482920000346192633591420588610783903656912669314013695688780096877927450098791589951875368251284876280144588346244266216418729729083119212127021177460160063989509248045389813577765011834565419822334311342206311897175303025114404891899194759955471118096586075708683804734925432681467097295753156219972427586596271354587254741469562792810671011834446208434575684362777765765348425891703281359809993369640171457117490552293681037290432172695621705036630535559878459549785035873210359563073141080438013410307656105731932313137615155157886052640017105447322799974488159033581004537547727050815621518844422447073436149585309448472251350244131447460773074095645741877107862029179388979285484904862335696)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4558058486881981532,404836508775800176316609904898292003849038531307628613453271798953,25151356629110853625134670737806517,272509021838675513879512068524073784515,19797969284462789789188842072577258,1148918897781356830640584804120469647005049,3297019801138435450,2436495720376259463445486736765,297423793991242609478047102,297423793991224984807085440,297422908385274309463872899,2436545287220325404174139757956,848832104043909,855429173810566,2505888063160026948810554971540,89891762639451184647570570019715009302907684001226,77102641976567218536061400380240696671074029278679,866424290088408,4161710929593570777,6179761399573276011271542317629239399946682607125392692735]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 843366381700164529055876029896461413933136232914291207293865881824055914888960306156035860546713077327867536397686068539932123399668409107071584099440739414042287820339750125749223940621377178155207800502902024967081802121550839891314316611566924040140585631092807150762727241614992951849454730917681646218341719750483159368719306679250327397138343258237171727235981748983029061497497910494755569380529187957557622513558680741963698104763059416234435717613014013216702025899744040840815843377275733948484060854748173611721101526117554254495668119682111274638574713293362497708733313088080868400958642776713288941872705645447547737830497192055370334464768002316003084106318812945853456360763489086976327208063707605270248248664524702488255011073044726934726296798017000973026231087287783106836302482169984661981415108707881044677784424352483295951245537768912201030917934661653781021767966170341312208529476638860390233707876048718818723432192232366779260306865759673072547378344213693934867791508441038911734344703468707012401477220428162501471938756115586246202843531410571785333639777446037774298555412173265626235177697786621044040250020647290774533782537834768149164273761832892773139330519335503400104062786186172472877025400952744595764988114125570766010450424701306539810431240717059004696488438283063771409328754501053931387749057910828118860168310170041300703343893723962464401202831724107952716720490537111357521123695410364140966199744734196620873850535962006904681677541874407757538433619761416247880725580114138840611173854865893091996384377842455215999936801798913151730288773950960946850918626011480420852479427815621184741927538208608485944525970711236406493888077412168382024968553939124655921619310556469154839328988309973938364698505041778301261406539617141876788863545811064922785975148699292413311848267079968596905464504610657037772071383411413763402141438136776915465121339428726355318429242531188250431867432027755104825721133293209263366652931783176637531494214595752637093534290329092441464986745937617867722827523427707340732649247591289048405093495146166452722168952878619308077236185995393398068665028100752208912502555406024583329159167789584275857366184346928699285136240189387864799154406802622616625383730361216073383376289398010218678333973802192765842467673820470726431816474522893799469603539236208879322293707915928483205990158197273203428383415301225729296315325192548399058926680113927611201709341962511651729250948702958573131180978956495433361476637142039723999712058907194907753523275910459232613017381446820820555620956420224318634760612919172576805766222432550918759622347148901322244044531372671383660074321357898086910346503146502857786122693218134312255169422304936265544886757832611354479218725698753292936655439313692201453674958461)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [9411943600655178043952807663603594067832608280,36306507265679009093146,10304672454430535894237585413510684,297429844631387378439132701,63079919992796474721823203810170675734704615344048158765651507,116242880052,2232337407897719323949993558984027379045947,718444254030882932948745075926472785101810319791691327,150544080588683655753023490577440790647425903499003,3179184781248305400570537842429,89891762639454508204704300303402241585080490137399,3109852876785516261938224764729,736393319587089044860189164584358839271043492138063736,736393319542384104632898109605139512419960507985696675,4558137662456600484,464033369757605,49419009596107835128432509485988465533613929788388387333216255]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 316250477839668634700133666033463478316781861748581743511717081365493577627986136116532517186769832904503472554201194918541043307588188872540648729452049526122536997034488233329906668807547633502994634620466171990563623155516685575286321759287980496025269488908587006849774444058244876954660811850999832031978832744354193104008091907405763581262016477460242934878304493261992257484237291228793186176749458852411639328148330405989907380446273700875930699390446496458722326391348794818650928113104159664746736345308758813617967324007401117762576456476782335371668800565875846251976144790621867353388776600971572406470103346719734488186944043326900342795645235476610091998344442069272826933659041786552442997948882982567018979030974129145872293787161903106859427018368969313494497599806722381535856203309138528076478404939982045911524610315057708331076918159130582697866115229601445544217551483192427205358218838349767803956220147927157093883403434493522833984527029127299949200279109043566414453200814695969409466626940870620783337104980897214206006716099151268321956292269417160260000913293606861592602514526751186804463126498485707465966005831445060594055354778651395810291789533845510554853689102029283326549986058375033718969946542869144870336142971738627252902389254078662885635607949312955403394203325148938265312246874159052927096434555047326523634143532856725607210725991974372080036349615610253979016439632887609297345045350089874190792333752747751279048856596367468188604477080650185821126719534793411647923301030243994345689632452947890518984767909964645955394233232810733027802788012165661184940830790816289449990834148959322561455084694415158953818069299113236170395474350539243146826625656762307538625244607644255285558490228547126163927763902648278221624452414803962947680030429384273865241655799828192459405394031363258325912096463718924783236525978392408878693851598639580827429141109723186423069993057868583728718308428722710235864158212622075788866908643451683766205074738970637695659334069040662066638342832608950827317148494292753225087609472431252294280386237161170892104497223796582520610380770373184946286917877261489959994917281854622446361351489881185151154560799535942875156312296356142344726857892331402872139289998899373249961196846944517069258497129160078291234039073651956962165043429151660144743110430279336325665676417757878334626679341538263681523892423625931898101629317317390386952107729338818145556016640835141228276610952095736419499747930524713016382767437642957352750193578039582041264188838663282721588111312091053832750950171309635388340778437882804556633723331922294199946595513413539546616835319372786010031482642098650233157975749717876089697552033092740778680072538854239823043239734679622536757170973109232785406438211896263175008717211181053)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [25962752079892577412450068075026510,30831758439430249393841226309343311,79197149378,313124479180596406437615842,4053725705950599395,309517775130387494726539565,208709323008663525036502716927276095793,3441152579250166087,30830530399284500837764638585559368,13827670832345931437733634192648360555548186962,140248888740765721260798091639269497177,308313424643772492255566172,2525695102902987069333284624738,19960178992908758046963369266321792,30506833841438789524410717720811907,101210691972,4268572015819476077871829358981,3179184781248341435960600041862,19960248367123705682864207402867083,297422908385137970022029717,50825448264587492318970093338187395508065439646068681829390793,416362071717622092653772764458913202641132851592033425858914818555,305886126974188924116539903]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4044817346105436207882937756834817576539372219823775027430237690982129030666066355105552091586608047385746394960858616938946216207892846748051411043011881377044159282516499990362093043725504362125497009294941145646846816495333854901166235791963214161767347478056328816089192043053049138518087500378214804902270813642922894724259972586190475437436253688218690318708207528928157288257777744737295137481978063301994057824040553334494194618389665164040527263215289888951516258649891188108506552156122615906074042438205201594547462756466427976468257661460231327663710366821583741218301261095160010915398466720296520328905739374473261229423287977046906669072026529817773725660787105502948828065731297434751703979931035372922084185354625638549405364812114258160910952582029776629967864107908622099307423043115808253214556338403572053181908923609353351051327999980369010882076984772668197239085775712199001573572340035171465498163639437091515498939730895695069086654050975467126764209105702984026067628516226406387943710975729780002191829424333566882308185538649384152280506828402297087166053255961861549027168733467026582932102491883588022513121252022177118846269291662685510191365805970786927641792889705848733086111357491917949528999339976715017298228952471750663793180249802874411928348271426033716676839580911095914960881150179952824308776511284042998058132232339029480732477535285941891964883226565118844316963557262483745827484995875864516342454778311761042291191107858311849839953175420548991407693449817255236101044630205891216165627449763059929433714191712977149025176531894905576153482207558821217312856944028620159184946509759942590651412688278511027155333521926333457773726699395056616156576889545839865713284440587751766580017747726210493594219966958891903034088732876455384796840231021637906776698958394663224799656269264885241404234157790763610928022665293652450531945137341523402738410480247330821871702978615200863871685184802577362048406859054211139576715677118200645664160775959660969835185507023518554923279605571153387364184160099866534053904142437042993572873040772228277258214051371852748621733887009544837929356492094907656746594730982444355817700610776911824291222337056707924599956326192969153095941054278763487330050310430386579592358750588701877897691705369208866261007321167152071077863764744232764387853938831741332552875925952845406123252541819523937355954383936992079350409002998018292942250272214291276645862510256880217737883831561194392652572843475774666361105709642357988189428769983973070988479953037661771696048091218996456048585947812040183678271799678513642642211137228129437355181305705592409044401332344186945841124071369933801258310726278654171079915677856771739954323105677809212027008778171665479749841597526964037780163308908874382577155821805486433314706225185997981561090228443961291765848158678676231858914291083274487174388497324696929789)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [111412484646,25475914766627096899854511486966339,208709485287821148207919912448893033049,4594091676042730074,4594091682484394587,4594091647856220764,319173093982479522598754958,11285522006619455599190401077618792231970151064,33264875110021525403655138111298202,80427705902265829152585056978344516253,11285369560119075018758769633512840528726465182,3296967019207793313,19960178992908905710994522789223080,29856974723800044570508589390011050,1125519594793703848458850729883499245504003105424677724,30507269711186178832010646824688479,2525699947904433569438149090144,374784861645812063100148621,25963385923333662371094558515043214,4594091650541493136,736396243527000462151146938988632562777532282562288637,957924452294131051597464231567873040661976719407094783]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 470373906316915118908777846268630273952920268249438217992921197884309968705837794988803647256456341656670590689246200022868402935692493038361586417130833296590160511626982346480819194859089862149963836221970797200094563521100424020183584935014702162791977921647205382880181088156059161567546673119257197862157505865461542621200556850796183261172419423313570543619091243642770723575702376303473976586804704488703779267655175438449668781135148383633888242634926672550515003085742640436724732102893117233136115409167675940918326997408416930341164176496421875118495917498861641478609149585405370688614527617355070566384917320673653482980567971149199002952156121171603172855043882266954517564918403649081357573243982750362889232396157442283447795534213242091623962854506380339692485897618121827132116731532680138900957943501784287105353191312579662143603999236141120865415580009475131982554429736239865412214559619488830570251570498493500912155652442561259109586786897619313636350179323722818053171334052377254046085551854306208253624689279464634688118404565875987660646992727614329010872631016568687325010956482838543112297122326380582170008301202718928600485528577584320651651156351641080481817446551812900301124668217222173823709327904396910641985545259493381291003015406747054034112334641740035082632607627033818439417260318127486164322612430190665774810283978611724761057755240908855027920799512164858893765889727388347259799054595579698193273042510301091162442085597035296516850053580089718975781959439156508108766019440513559195569039320302994519747804310211529906490924511022747223203993493546848381980189391295503961903588312874322009499073121916533926845272784217548246490151126194253335146069834533929965406986003416777398764420072616934186113480060381783710298447270126188880881455304838473889643704542766687113358338099314582047666165325109234555870034170471803156827040845028923734847081312505709249163175764335555405352280006241972620538333497607404768332598534624008730076044476389231026068272139066206026266424761729071662167879849965781527709590584278261821372348091672508686283828016594611052631734556422078059485069376803151389954259724376485254338126290230403919420448346004444660667890320170445379665542575404578456757616710141141340348212964308718402876556540820846547317978422975954638685125084150924716835610512612884018122021985021152441053582503159937003842840136784938007007980607467327103586310922705243818538998305969562973196888207893544757557040306907465337658732258826047352313811353509498725023157618818833440437504907503424335755718583546523697865760919050505801655522980159459589871008532925871677187426502579546947264738055525493353636583309139739715279164315353218232780423048886878877108647178332111689347670373727089019865658435268730024943472375061998896194925313436364589662856321591076)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [57112416776864827710569,36306507129339567250539,1192489662579709141696187552769606700375281,101210299634,409051884002548,3477194576316177655,88860826879,1119225955967157794397414497537,89892119571167048602335886612717220542264818671103]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 389993705212291401255876046838728769782134996725895985119043440126649446675270010495817891230856101831555387706614555088842687372453030112325897221609621516549557072213689079739640824247599123423579806976359472810443758397101689777050262512111473980871203692578986265795928401751812832328816798411079898930233290097038780015572904879578277518313873218975926946352880972739039715815695120727511054128483721677963528879741592553102106401880607687962242578915658072111849793583629272815521912139725589090419530356508655522696510788771166265648970018382311146318568666032502208834210702071582713488147539791256259009735205400541849539518895731044648558830214009350512955502147037693641546084341265106892085867680639101333935549512762695567486023326640452315979608399506951201168228897598073987888475424644805826936805419788530238842077268858942822152597818086173563370592946015376244812393887802943736978974390480307565770020773478726851044923538646073497249943901930627047590324510895403542680284797089359195254340710862936136568094047815111571007852131663891611961197997645516304152700856797869484402557041186531663032650158851824150054217930427990560882615432583558376028032687552133660873505113300851534456611625373210347386775798484730719249074552696426523834580663512003394794579516070154253418698101853443609616979131681797748592637007401591861462915743857273201895922137396661706082564746272358262666444597954297395046104378894138338569215875596362936746872146763876160955509991096117099933374019784549077811363789409755249557410649559071898800336652392497677473781429697494253292294395960740771596489472921745122659940916142001109656670282773961835014565250780935083546152466733943535674228859998960087918886391464281411050663697893028682447863493246033609440025173278105108407109352591161258185724019259135274361512525495543723828991154578684169585526479262352228250919045548595297679780693952028083733499482936351495397736893323939247130200680211607590492062599144283706815720334054568961653592136797910941814727107744040591866743968132435474728560299070819272257279937133774809247039833191712362559120544911562304259899622276668390801689150914959296726742989145478226153802016707297303446047427289224546607832458310143486091039228479497800077411863406381170935589211936804045413175042505800830964875887628203362148663779505377203751642024738163004642073912290875272672084013815150957467818557360462212999786240948424806280657954410598462107949042392579474648541817159980708369134751751006260716161259159848667667276470287635824096466118355773971078638259852638213749681545493638395367413885877120533686541288882837945486903993094973711023359200910423377887149822521915417358173574790769311414769195905922845973860715743484950457163521380746110236149539370788371254105129568830728)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [113558527649,4594166460014337698,2476109802076023400420111654563,96378265266,86178111166,24502240312974299003035039470788287,27747505077725803496247984981843648,145567585764124651085942362616246443800,275159607235239617200023450577058012956,25962752021863400147132925538180893,102284238622,85080734083981416368874858088590909219,4110115682525797128192438837029,102284107558,508035311673127,19960248367122820257127883481489196,26043881732822706617713087550496558,29938104376723827339110959797411633,4594091650541362995,25151356629111296455078831629246260,25152713539559085437913798896754490,3763646032554925964267913387839,3110013682957681929533867335496,48051658569,116243078986,25477232093217512236695176133123920,114097168209,18287661981031208285202238852541077901396057948,170161711735169264629319059953418903394,3783433726238289540885537300324,170161711735169264629246833004254994278,1372184012270967280874837172089093773991784,4558067285122490217,3783299521305122776650426031979,10053907134823060604636047411921321924063668558995731685237,309521760167576768899456887,2436495720376259351278656135035,3783299521305122741461758975869,128285998612079783929757094664918704022,17039163293761149759673090717828003870801862554,4486009690011672482,33588789527185871495945218524880805,33589928442902789144187557320761254,297427483448145943616004008,1119215073272697198016157261738,295012731510465797989474219,4558067285122490284,20771653708129330714904572409159600,55319407483471070944811648742945051182662160671481761451814507325687461572074174092529990005903996262015468183503,20203716491181913783767930076897236,36749823792141086236630,27586543309564863304951944952029146,30993433484724132335358417040023520,4486097662754627553,301056916103073189237759971,3477198975971041259,128285998612079783930423636205862559739,3477194543295504381,3477194541684891647]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 112786736966253877548485781348852779173525073016509214205085938516438557541382662096735710655701761365602765536067172835932598744941890428162392063901036501164680834340494370066678169890583066928344595655310290178443397762130821133077200955957450483209381788849814591221060367623215155586094729747051846596861611590825760809829904526947522413808988346228080531482177292800442763538322513545755319853542408973431127976210782902763956515400068008849628599685786101780230202621126814376357081243788113858341072903457796418269667843155128698668647983355621868316837432406536143559045011315423953789410675370443089417488401219866080963196626454777660911695519470941369297504604302689149134949805944799286409209626437774536280321956668129122796942437130820761083829160231471774401541814014370939338000827263862896401332549052169299958036518296229455013116901738683757800281020872295500253172985244426549833624210814737870176990564447061750678470616334274361419032333041842241127049766934165044903404465695690225396774226940321839942853557651158857569242310566147138636082215880780182444769698039112516365315898077225392648586273614169660236169706039789904472102740417747266726156008606695986051948878400260392297559718800283198518460103716125627746964318125292514693442919535778586539335027928217050462682266721158341966508535597408426351870841470666687650524855613271979377621087683069024380248295818964909919620499917317224919243910924695365114293544512337543985729975307600336930764642151427784222102301857689472592881164826898697013601437555807105271051160947331740744812481167950690062603795123736840371826462094246738315533578689696925048835956599123141746782932911868244746993788893314881888947248793853277143696534475419955977484620816136377013969367901723059127864849883698966444332955700095730654847246160640402401486473297694179703315374371859237539911346880600341098511853564871544706928893856751346191932767510086345778075464280169235493554871385362736774278726222847665034442324588592282050172590583144537600002698881474652687953288120425650511917007174518316536141606613151821864463109253303270219506910962804138256877229957841727952645438290874440680526815053293891694282831626510149952241463992346411775173457417475199334250257922816002272955738830989126511640273541262102641894546269314779029799159011224730800516776270735428381349255170385944054115407317926168767588335069439366113895612763639096234672509378284699600577835560720968034230196028299032337064180483002381476149889092390670839272430944537260586100120135135762953719635432092954304332921044406761194463443697527566776820835281912318418371946304422810634371284230247639812130443756502402090646639822623303608368166201712743324434248917349329429877484578956651335566230235274549036850442739233226204002573112477279633091246170839398665900643537411741784269921262990003189674723118768735528305698026042070052410948403200219273090625954580871933490649392393140822606846)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [229723062540843301801238654,28042366032824497840257,229723062631082424412086403,11330118057817343173454039544825763126022381793,33914447000181500003836463190286564,30831728870314512991428171286356198,17363624509633657401694420630216941,3060328028448395935792596394224,631635859755516942799583328910709858902257,29856974723800339285940660092444915,167502525477800362327216208234809532661,345591202962316127668250196387835285787435420050500086259195997933625561456916,84413118002228051727808036518541369626,1119225955967157794395803689244,104967151901,114094940446,275170398715242334524047754395171332384,3038730023282047431223268306229885708969976277112508090850997470180542700723118421,84415876667405124492317482042158129502,3451291180972169877147557805002237065068353029328423868909034773815732,696973397761134134749593911200478653751736,696973397761124231229279628158279460757945,11107067058991963210950935315927698074942775778,297430878405763610013016547,297430878405763593099420132,19959772940112653781089461259182567,1043088755285645739661412823655834167886664065288059040573161806377952560192031504780846047734,45722317565671290724360971161786265361315797080480098982007306129898349055]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 56233028330303104641207752751432326383962173618979033149125357020822492000481072147882901167440255326999302984962683958122769397683308534047075114693167775955887296127523286709413481450722166664096715206552060855870149855113760225553941661899639954356150931012702326803999967678800500365482607166396359307309653560804701697999469239867300862424799750617462269562307813736694913048729085681215408573594199230170166778418150796624815251234127082933360390375681614768670936000859740494909786243605744096445762185013572272763169356219436583632306497102501297636022802143243986067424883302382561072676334039549769875556122764466884636116501938791162302246142635858543955917673743820657076774435765005134829418114841092288271389361790576358565537135175596990104899575639514873263703888741211067180573706511928647902828820603748305854107803838158519213981902929212396348455200402461030538094534275886139376021504724027264757640812182062582569274158598669534457865588245801621471320529391229952391458828908620024511093247959911873723799838856711663145759702550568058485732381903122949431726391661608319567450176168113102560416007341142689032269476982447947249108175833949768622966332226882699966578198189616538470406250606365728288759571957934838489223438637747913125590008177336949529110504002378884442118706273295815261800251404099053072568136833904609522685258813592830683616534524863574264397528594567464063221399706640508477237812241571805400814652988004464750032457996059867719797165196237891425080113716143490114452550579266557262545053910806827216034206803064489191777176083577127350218239615788605636173571190435628581161194792667506965218652509164557197260573139068577810250194299122280770223474522914814133704010617014125244227752869918503321066395828800489608877696918074435199757122570058414693562263199628318022570716408146763186100213819344197657038175062341796460998779375829887808145667742288396416514579280333954066142124545140683912105164906045224173714953196648015513731465680288809857076568352648254160291848420846503280993501792177232681649377089518732411092139340739161822139759980595259718912046703981802616584736714720841352197766811575898693123473323366825224444785965771708584056368315411180020143790408841218370657840225931475643524936764027410992912508530882265466096694190136400613929621701149796298302926856576989667023429295364143848730668911228816199302427581464197058081658349393676712904140222816045584388624012464085344125748615710349997086728439207342458394195557693340054493720581208476573733927078215702764832596570632617762235504453299704208627579151023258917668025385291110204005674181574659960255025629324289590371012164830547190406747330860848745598107618842733340698738577397011540517458088937188326944079836896653180419029114080443833298579813270718240867981309171264303809730)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [7552904364146983457522066698006055738119214441270349308584,1306842482686674560739834924410255950455472,30830530399284500783604893213958888,45720619079157228185987224410993332421474015863796192933414278502248489705,2476109802076023400422259467093,2476109800747713465601858872152,4558058488492598141,92816327129639675033546594842166263259846075622275,3268298328418490935280196297604,18287308045497711053606274201788673347831079832,760351351846008217209875039940843869056337198709613552,3070293205454462146271476524017,760351351846008217209875039940845493324581005175956469,9367540714921271494223902025384582016198950147430660318207]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 192388020357219973665048802184195604850102794398839655219174722591344568794334235257510795284954896953068193448193442838387686321684234328797949925141979815811335984410554131202331746315427472845763922858961969080648988825178017769051894023925749629790969960004636908810455573842576541883417791010309951347690763468692480750009925113753725915185441338462956983406021238849943373540365946054867491432914329502013418183593247350708763773266318636442681654965080943543940578889406004715218821209584391401121664034484435763322614047688724889596777809492911380653445931981688553298002175931976280596566212345563594397594147675703904087555054836464703334147390182395340556196820202942185722783119866091638615882308655463923027091409912549689106849312635934633914171609158533993613904904342564200576991838928447661554106840798186078242983149932999205213890295948486201213373908499269306485284805845840263179512286217950778046425005505769666749452471243826126558344657993051359827614203076790892588101598394046904641895201690113085847393406410215255235347902991289618276251816625976043834641873469500411520251441879706378501928232975920004313874188256963497601423918836992533234146789114071797203995979758628638420015153887344107952099091848941676884756742086013239317611983786726159917340291817770859260222872072551741297437618149796187091591221725722919440243111851212722084714783701984724236819207009148015126490550126980667928149284187009501603479806783679313395975068189630593766460507697416006958923091937506196010557370213795460969940964281707734723681487695956091436995605092389627022312921075098341523526819282546182775391887653377371841517263997339719165173243154543220088300149140217296325320944419059619472240344249932588661939851592085452905292922044082755500178525471359078855218742500830757541099264133971708485854625910680578476221291962717414788585121612219983030490840897521733018716496358972149447051215469710974028655954788854806851525900395451683400361838062007715688264279231477707071068186012278982356525677172381730510902879981386792727122200274766607244661859344100302336389592273516075515345577227350235288338608970720140995666706079523063044825330657921254688179907923693465183306892750756297898396767625369085417913701167944566470618311189386260865750742456786200343274162751186622499620304030462498338217631917608887698490718308383008842247021896131808878289446213763833278602851617765152352399523938579070975598980253210075686409080874153988810862419195772477727278695611865693687084622299313824135011383455219213904926717349757328249546806848628752771766676505243087639754166193588903681462437667870920298526702454760403294916883468544318007033095191448285368001396444323129851893760580334333633946292760582675108342462080502562301814299680049020)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8600633083084024581014113005085720,11330118057817343133835122584415135812551582752,36306507265679546098730,229719520423795522978685996,84415146025286791021509352507558470844,760353910678157357775433898343286249875022008747435205,3179184782133857213492353770694,696982703330798934585419080196373282268361,48051725550,3423140371175810288,6106198640188817914418337605342447484006893818891448853755,20446897404693249665914106296050941,3387266301803076757033658819839,2416681425749963730719315993856,2416681425749963730699718370561,139944491445850604175865709458556928783376467895561,2069125490060475894263193245118615711458571,2270637118835467033053346847360646089352463,92816327129639675033546596051092082874475250329073,674701466280232208929937234616026868651706812871093597203680470525,134472423808343525672424440559435052600113256474111]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2540965493168961065933038019238966905282522451906898251763239278845860980292198243797867527547627232760277573143456061189467437997347051766945759078202371972844145162622118705039558964320624359704427715209192151649872348582882552462494346776133197132690820350383269317913752408897013257299549443003145994186750798390291248705070204187031061670747610808101386141855449970908920730816080243777564681930522504495003032323088656299175939426783231025771286876977105403281464239899518314325095667343774385328311521935634357415818478329415033290152579501753649336518852031091056895285421695642371108785763593141096932817032389817140385484090857471169921387781102408353778841641085256530918095761605140879539049680348007324356705002010381746760366520610840100840045824334576017404089436289406833551338234780302576238193909805776981636379313690976419079031332748311028387932763139556815687012290243266700601713053654032734142078679889018885197328024548666351831234546395168795458263010555225364367430855931283742183249159950837583580912649997413264183319944262262484994101345808991439636607280666812142074669279629644520575785113803034286616811212735299899982679103513298080579176213330937048375158725916357708132405753242125659258082241654949846839213118896656169620876383837000191016220201459851731600308185632207895419229049845311112418073243352397889699865729674545218430745540992828337352191681597394851283680930943768061602026391737215836617810155728330551502676449977051105829766533325852487506299770290150187374823880073066716049268145995014747241278124408501518108486706701276074503004683718367103971465318960114363021257639037679716934990044322903849807999440820179272205756715807301591512857456398926756244481111880167341883787088394794986771449785011381731756185041225110299300760247586808056091386538865484819497725244260248080041624330144982883067420127155372460861497454654960012310705659784822971542432239843591245934519876162434298913319738627686875509001798324155842489327752202063410664797441708411167057067597912960330056926578127370575649111576414606973925176153580164647938694626494178781950962067508707090983972798208648467494996030590369076215101427429550820495857079798343538967773541194941841596352507157343877603510597067694898140213558317582370482947958843487809216741788041554107165813595694519145187887804962045750234751510736517317088077064787100888614291224864678319308382832814294433482748367128615066046620311992339549005337511299734225444367147576055716560721849903554729095852058400790052824929647738759903293921199014612887719949444885936859130624268696022011697272950534943561643593739961984782864556313449106718825604366296547094181112031262708840464773439082304936227935319454988920495698088972172486322337099188491379182496)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [9736121175700384762275386838558412,11330118057817343133836331510234750441726289773,64283750568638683981297920403881581428529650723716776135108491,2831114799769212727407899170827323855427759486942505981464965916950099484805572607]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8430416722945614007211946283737756344201217596527356772583353385957957318551608903874536360123495066907867180626219877401650943104293169109101468523468223517662274251646900742083703042593305470347907828268229130099518566820852589464069607653418649851387573403155336392444345031157206781134254672454228607888891438957706954172502826466606821396776004155693235644773031315469237318343222355660955561908427891265226228519631378196332139554624090925783927477164580701444803149455713873283878097562012465902373900753686477620251129477504897912037626595383552641271154301148354797915033111165724720324611297425548813993288890097949528551648085048637405091076599365837303011562636808974468828884698964256346967751246662710370826357169728807725214208663492421979366033317232954456639622826974303533830202501206028169394244424279139824952454389575424468407924725551416673789995845603725343497454124487027102850355341419787913943809378999297267813558377113477823303941780102645472356927318650448380188093269589493934555798174114172594577572303899825721278763685720299381077214098716991399176493381861636772106528451099594059573020415613566003657609802480566810137152613316324785372262772116477882653308966595001777158349883605388420528671096171181724133967423322495503608736611477509436307394718577305091677442600208224999870050077509771008459891743012047560131936628974278745001310532817999890201134194945581580010364880034907114836404900810120280032863549866181603491868249659419890354514955148077560715620959261452025789606490042314342270836011839434074787179641782082582757174865586392590391940185994730643972532090881848887920415227665229450667165995321380847628692990318521324373891672633202892187898064336493088598789088019179116766849021011243051434744988661717337204645849781284304745209533085797414033962761840685744167966929544523346434730562937034848141983289047534092322718710379652498937250905951909310527939266265458354669034804209812582809259150576933955674676792263571721590754906369732633620391956407116227650589846498815422190975910990094764844483482364867861090397819931523020294579714044984911853602415099694758578364919791911820663358055345112254935024464700355391331360329103106148653646276952807799281451583195671994303053718381963433937770014549545677852533599300548565356977625421967602318743023590554943369900086916479906017502962232504835037243744971451293265235324101682390767237116040146840410004516118422892164982322890462362661655717276911739511379271907151852015787815049600781400530230021089905731360269060782221555567098664272483769875819885765305043939175749695808978590227381457499951867578758659549728347613506511680516725819304338113642047706788956799499405537590767298494400418182044588649780746750)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [642530212165224627797439172829179458299912,2069042418097704923389052790441532286478428,302263777022421412600588582,1383071051979656144264769019867958615091500,301058836564314606005332269,62276402098446836204821953048224699103814340373698085098268979,9168669325553289412126479876532536,9898935108905744071087423971830073,112484329787,631635856185367139739608831080037912553790,3855202235630463296,3451287889962442194604355325756535380627677268516972478990376630102360,50624531957232498571723283234076538453720868680955039576893801,3070196483124643542324197960051,102284044732,1355847790628334278319759990412968346429894,115170388432,10973159127339971001523208502336599061374577105,75109738728690418756195016480969271762,106041289171,108808341820198209905568213,1747731447442171961022563767707703599573477,1306823210016689296774668565204007280978407,2991152077334816495582800194024,11419359170177820721052016472733779130108258802,588049140975613677539383123599038117718521,3070196483567473486485089397242,29856974723800044552443613613894140,1916689623503673544847106924331067232987647]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 83632750338086000050977973908406209724529581026011825174686521317462344573567755878442693547231958885368082541118394301238471370835592057123734883526477662795826988601385722601395162023358274906992859332015275789588410801876989513879560875823808138887989774682629006309623093290302204757763505669602240909872559257572754620983529491089820904818646638018388865497045808130516661577253388680712133305902534040978956148100119747911714509799959085770547083252413030129065184938541573913722696232232159805702489766010742341631250636337654984744557617749220137098576979725973527046310657807639244786587180446885246102916826730376665554595769639174055296905377514190285836996998278518094218063965533940716274791515525494705110231663159431068494558429693802665278566235523772119814749337133413298520909777633959177916052678187671369117612108597403547665959064248888649866564198820127261729934559206795653527197282934437618696619928023056231652478698671092389476947039390598162371698916342845175911478726559578187735046122999418097064332342906135288189801617500041386567913839336299514171674184411424789016164713033550257257254875881682433919362749083599842843715037261759429264762574159174865262957326561072771219109729185099048181288225759852179361289701378062522034551945227507534294980248412464120218486983973378794328874496758048369650713276276175199437695738669007952986017955961984609020719231360510410420168746437988073075340338083588484690687398491719160627555488654831259895824225954279152702666328588801240093935537419320153564826238442369163620585707528064674163573626688911919804643709383372633048543044262692938165957982992747136462850934307760149509062571597477323053591346679785689075382361634799408515994576652788346985264248986027988871804336863807383832464852294980992050142763423255324782810792830539174609823509608676572813741536408033791246575625396140971918200404088229018484102990726494306539941629327057376997216608987176231497346343233115617405963404668177902272122335238493238953191890327179491826420664428890925122842621445933847536810935055228610787838060497259465676865127155670667676513238883292633878301309247594727539067832261668411439477583538462700083743289845113156805411808499665502956414375463863628111150014396471551916565203881306384745424814554223898759884782969886625399360869672067760412010683653496189390741788385299322581534530363333948841111131251827600527505538715221791961515553655533023648712931884273834993258914551981079669276391951680867855282855426649771702480523001370296197932070216380930087721691602395057432172762835980741644595408386072820055171044918637709225026745665228039597466143988154260778888247314187329529366391129994173458018703371738142302272138114789536457049194171007635775347686696812457497917524414863596289820387977469616422829424264580556509329762387031235965784232)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [459410703171527897864088381,1388518230740618571661052367214966217616198,459410703171552091414866760,459410703171527889273858890,10973159127339808742246379288973207483364289395,3050406367162404153156858981237,11285516567420281887552051147869839089539623804,10151947952304444338519307318538426287549198002327162596222,111411243903,86177917824,2525698738978613970200258128770,605596301626161055278440783813794277273251957823125123350546623378,6277838140764949923874135989973465620032276215841854204927]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 13441742771542447238859868409090767397659727761884547199802361094063587786586658979432596247380620568573026631894713967392009315967545916598266669571584280347661339429958220428825847337478488865023213927454684472161074828110962778958888346533012701523722694041760108860261481995156262291721892750482834324434289874961842431633186743614147097433890685695496002058389904181746497165884631342074304691550980823623153408783592955196768174344422737781437102439401808580179949262200205849927257851562397385785150459324653125300447791465291332331898701736497789214823454952787003076727342080137632036435237305972773451050997272845405704548795885985974307603991020029602050686664115981166142283577537709891067592106637046012159642061561413498305428897132118962780332646076480797092606558797313609484998970910292642453387568906884297610556710073402644174935993065937082034517122194324332819064319705676182493996795004629768459224208013403749889218849109793443871101145616274545422942212380139484220208824203509394743921992609567629984236283675671917737899033512648545309426347430005028693632128400374056174667678095882710342315794643747992471609780256335794163404598326853381792121371459575952368821309637327367929742225102481384735261573149515333442287411206890576511059683945044734415349011529131524124011591227880947458685656808599402704218661466649588906019782324567002745034935257573309762037566685967450332718370266923169000008091754403589586565330668106350177241766860879519941650963979063981754444280314513274876586077786901495587572489879299581974764720302270546827540441529793401145790315457202627664393266139891597355855393495528420027142176609814034314990341195366157857024249653142375659943596062435280396388974827454806091275486404024453250136496666356217691469513502138864733609052792560301307821663154714295374287806512487123453152771341050173808389767376293821058226667875300180938203147455072557255916168316562599368421966888899327167232903744824537132722767133270534208039373922206741708272915812323593221700143515950726355579571113659782159860150459047063431050331856591006606657206376360786636710292058810859506185097669017042170566525347050379219021785306049413556233542531639676348696623382174790245599346175044111556948552047784938395620062424708952147046549574362904793719743201615373726153260369708115382693622874231874584984920273490049583378483109049848319202607674782501194503345923147554117358750392291806052010095132033455831258073562934555042602460906437492305855150832507918912558672945273411349049819056506081799777292682981170485872110999039481113166713486671161715324037489006069686752314664468600329173654085277351610229668368085633443003157638750799740319488403668348259890108906332927860149566954703020155550578641348)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1747773322424286366500022733507257425112101,8430667225865096931708843570619895348655434798,107114835116,49217848101431614335070929643469168738864348052115357684346080,1339496963786577934977701909768167513533813,51226863959709788249618811561368295470316531549564863402356103,72754703752,71786506460144258936858119873542565258,2535534551182010452659606695309,49419328379133616586062273612666553079997267866878876861738484,3134635095102959093,20690563687423053772203619579276792,766340951198824878658454770362028826200009418746572284,3477194577923681789,421300393464646630647273831389716888317287592114523133670844739071]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 188114830776652962362406219523911659764015098767336242283824751630048263782077511494836305746713378834357564241452578693868220223134973947065792021801427685735295895111694125654565423228825224023884842290287283152200365966113632248429278302069648500158959106395985356227197785590175414464491190450765902000342582716096490262585600360471044607592906346858241615020444038940432769595963839622230188342226313795410203700918478251577882818392913592609175436278538190512795869932644038148296775649027929319045094623407117260825754703114817126762615989090134328790202934181057840076793002645092639324740700106238819818447687208802697496469178627002894232129580533549395092861046558828267289052045282482747036046009765535949639549174277547861171752943612646126029596864707817289081320095132702955694741851894067539813386937810295991315340213197655325860312818256643962626109355773266243794389469997377762015011085880592077095604179335154716480430224918091161083121146959495496639121791956775902488607311954629492927153840758396628503485688196385029843539222996634667004181162710513802604380359278022875818270443839184694491731368425188485513579826560351708138233453369718138745250556952349561727818930255710588988918191427706618311045191526944461338410775269259057455468378369101340274479848416816171376984059834547249355190169753180273918633716676898778625124419288645090615536656393465327987961147186677069544934173942005885252320605222550504881298019298077163144173652164007243372463102282800903814778387084711626368025343978791974745971178889183718745445877652403028763605869935690097492074969036793159496219477911317599095200323965779437998234687088824623341717168479359211336922320400156648082209941605553350341917276454496847468681116375468800314525921694533779584694890124837372691869277571208770110780991977278294927439601770716009336272947194398759594497831682728812578006252817928376895459300904250480362820212734752095533143385554481654631199149295699224117937463211961967119253798146375198205610854467970694086321016919168606917979081828804336909792839583529336111933389710030455791508895870074515273255918705814655431148663210018168059839221930859340978703619984372353303840260611767387123151549938361218710254767817041913030842018728772380507588041367361598585236419856282471602349846749400424801695365329341825901511214425075445618215830217077161440712795361558891773884261243743942575169398335833251079359805070869961769623913068378666154379417916017202601087462940055138628295053091817851951206069062872249191387153584219088938491662109924668718863081538003190864930039493912336261342164665284243814260085487689512290836950331303274919958725082929392273160593258936966581053454275115096529610667265640089996972443875019965499642525709756498734499098)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [24502270023535241852161637049773624,631635859755516942799583274856517872201277,113023102526,642528218566996242961017271830360450477634,2535609513881102575493447626344,696981374102783361978372308610254248521338,135204155827133928973630319557056680825087407500924,85080734004733915321735863648983723813,3119739471842978618173023203156,763336099371789873331251655572545175770743908720586604,6253336169216739656379561286602570850246041210535152103291,102285619102,83085918475215906520611240202051530736,309521760167576761111556084,10973159127339971001505073728679813213479383031,6253153546178926192925595383380460082659108293375704870911]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 19091862914753132313081179268538775828446614902953657015971052767581386084745431572443642460675014336959142592097273625955197228841579448655424137635085337435621395759286948606954219760523311704113860617696310134692324506535354652349343154308768479933119075022206667360117451882436529606100003397415357258770198385423335027446405479313483968028947717785111865529521830206827390841047638038296624223844523714661366311284347027483633510363485768058757066987020755474114486725749364355982666780740818665151756009223748865993024713009266910253374142261452208244994532649895424560957966811050227751345393601755954516729872986978608892809779306635870005341246880502575053700743255859915322017002567325526254410171912611202935245553675033272262946762816021600630789052579201381075593845672315744173412470993775384220009401620697026191411850142376968165898745520624290939827575554744541069925137916551103637206079550826486460061262198053783508428124610978595301051855243460928769532760604497254055042993730399396742636496384291092905943753321072651794522635628604418564804274325798966876695356209683555469214312777418984122933705605011700004836579246396735404323077549755065529636943107864543652938057144197680892133238672496397552016955489178997517654720449037326810778558011510983519523581955417006643906080042444592220363375475252968444711718038033000098439309685575388775687952699023644585650928807860572637545408775195297123352350356689808558205757261407805885653250083118236606090455288796567039027102482570697791932808642668530607176773477509213765604264562706792991770652218146310110103606660421656901580418890362509761023475600752490093527307466550266386685329993992888843419344158125271585047641390581826634865144605501098618233055151585677941544486032854743903223950840548511214680064638620001445674285131900147397416472074816917069662882549129392764227810104242549508653912298356502518335906559383052000123891701761364006059454979230525927218843436375785963991737875790252449468360399428261990300438706558303045932455315729819605842360513454579325077127533313950112790488381626984555390672898014934448697422257592218034495249622599112192276247858082327849542189100162089795741396973069341061849031822181099938318367028583828424905874698133611138224729894696902348221267618184647056242385272276897869038961664139240939878630282930110408383360653148352389376222406910424898563162150929455684658031141583173243435230627249800259867756229852158730000308546535414541539667302906575484679795410487458339540626080745363274178144171331339006308870228226485515092471875500752839834541208607603631884524724036858761430514703352418897758355166549140413019619572117687251368768279684934982219463402656865632194301986330689112484541348268827813267999511187576494054587411493166625669660190690321238356)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6253315209821000294319547595944861187333929319570309263372,9342856161260282333127473656658180396277164190873684946975,766337663132378541489594334457611046897345914244837442,419650469557942584610037179214652129284744811809646914017279488153,4558058486881988882,23205196053572945155724280219906337,156177710480427392884212134201585453990732083491766778583442096866717226076712571157361012,6277838140764949923875465542487804194332771512579773051308,4558058453864428016,1897368297116839932281442498948169222209292888719672801413830189710949079541756415]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 87047865485395719983769637750683414556455799514212690625575963566950495274262189235672843007636801461434086587307405410249222410869752983067994488617512399729419456026292768223264999648377637531688370079409311341267834849659665271597219541516774683536485001705370212266753520913576274356893698382956826819640747426780106791658484799898283213369278339527019222469479671538578215970693900040858799579435400432500253603186996947062094083687500789426184551556597389853002284688057920232641419571693235690465864169821063892317357737850623137913703220833629496817731854408218096794138901424075972054869476987117885578693758409527029974133390335223175147710230834808366757533201501367324705939423827711555087852162065613174548943386523562340877811231739757219299332117845312892506989372019946872766779782327559878918447815897091719416795222843260708995133191574191968605368053875734578110560438562842662114808721508773402577142852071633361458057146357216382339716140358592836658778884907744777445713587889180597147482475459754076271375930592503411094875029451957885092118021383849395363807081768564291814171719940095855338331372729699984811015442832406955558823061148774811142901853458226440176801472485805469597478378986170768534243726283594938915868576841766642275490721154808063398254946035263527960228705430473081363128401941488731717804964627462858445143966189384252850115518004183609311283117187881879954932129741000612644460849110797432432440062236178927815922655848860611301216923791985068587745323598195139207574572532084143449505109919541179232798620531934889174047231256645136842202668892769025501756037117394246061855573982330303592367353402752667185474803439681975898453232804343350306228406345948359921040412432547101176616441063588045386942222920844019692833555604967943430801808265145864474724203953214135056558827923871860561247667801176943851310908173851515012929033223377426837869812076271994081053668847291489868157607834296134636113945504376845460624967352071388453481315033789631121420394351997787319358920095167256428223503324162389739174898659644826723754025538193451282332248781652860338302021343181506505168086344627686248866013032493027750048019673325111263474277340175940679251701115325635994004083563668697622274256528180170568104927351383821287301770349081707484009245795531234304539283852847496191535384698059518497210736352491831788580517438204552572561621415467939195381668013030306097001858258189345243788742009596381810362902126294748763213457271633659927377718091093310102899962317954882546073139107378648790578660755121328675936233173458713959204141785397038140893671025930031167417501471582836819858660635175030803492086631689138530795987010160382208188053607726802090133271196434743997984837094493996184400683708349685219462084)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93547077948305126573778057538357429679615151845932,615303635695855944480395985720901754663474,4558058452253815355,5575801601938799057626507395550368768130527910,3387117599499919468162947461816,2243224448661281755179720584708045443445499,117291082197406898147231974490359556909034382996233,93547077948305126411330606562090544451083903578988,15255049193482736258607201758873066147771560819,93547077948305126411330606562091210986027777668094,3278763480539902975]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 547196741114706188322480099702166352506431172727518313027186804841033852027376684265422955121043506620216543536639626262054143724904277623309513275666122615198948124640504351155485523314866108881330862980128116974445383140510323171575023368381487357844323753638925979007469096973059420489223951058550646070690948297747549707286725724498593941128053902247071387395052746841885115815472706287137228844343676125305020735194570443236956279463727191226232889162273723152372649026194562722893136499963244200379717764697281549674730051355911722094643042930737361067074684926142683160003045237797631671544082476085664146566991998575246191391510806974698213066571229663664660142012150347092101318626839585591880702172297281148388470283335841395675117100036972566709175404434049158483862602372941932049440445635279829538063390753045532086852624010069968197279735595688030506739032738237711858604726147218515610745753585389090034413958047631177946132568702652794803008365861199981507446947346028859279315364066090519326167495123100512246163535588389349182419368089872491845188476326187247992088304168816817414274078830848554160623777722450696880611832374057918615008402874647381677162766699811896688419517560820259517204646301723630076332221219266391887303003617260958742505918735951115486605216058767465486919003636089384006063660335918715358703847413658436970188998646869951364031006825174035956637733998117852212448586546466076670060284032251012434195226238111970829175581855693866837900525111853898867695266513307621600148896427717998432207773675949581460497073295848843774805068675782975945424694679829363199339998326689386022201139584096797827029254459212407963763587112177739256333930972818749445716973552075012507826929027571827311100633458647409480500254422805880070886742235831217598714422462287893508457132119839617745433713551268100746844429172418630881197946436876723081629143137811427552054143230613294250737369431122800722399665940865269208779539935652827769039066427714328926892710536905910766662870807864285153401333201753696260168431174987723303268625672396608419800105164712897477214793572316541247818268627475414204850507580548984221805699729540356781840093600630515346645789106254860045448150986391567337242895060631505351213990450797716313868105360502978133282576853047265159209972592906180643325225239188598016252931448435809235358828426505282521550493330689422292759587296958484692234967675915623900535124144714579073415627897918523852594477587328661176282128025497865758612941504478485385496496918194591212070354408033068715461403371439186187422274714405386114275404843883077648691834102571832558247687401024024237024472615084285365612481201757666446906138883135358999957079113848275736572206972015840917842954292)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11419321038611465626383130683848943410680312839,4594091680337703944,295005056547792106556371982,89893234651997075155776279313693631537029296567406,664302963572076130396118206641637491356863,49418715356964354342454800926217011668227814101584866398057691,111947724096,89893234722781126009907387669700799026858308810059,89893234651997074993328828337426746277707964626401,419653080832264505103859525570330186571711611888060108693136356838,89892119571167048602335886618325030745070568879591,222564868873169628352031823193696542207291272472808957855445318552816033084927]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 417382131217023643594613344045573420763513069951789637559393203535495010461920718913105719686226992633406489366827743377760575133806889038661254716670927425761330925356762395369984878895286411676167104101660353036639315952036318820591080705591790117757961527159314086481964206157121707866354004605829987621394670745469762645248208420741489096670159506669964603343581444627240080607848101868610008698170886009015483061751048645085629707348050024267869965300748728650893088141935649817130229421130897220132287378697298687324407064732131159049440423194423755262961266204551832256738862047480266482225932087517194841043610185885808122970979339256821771750543048841934769774628772422055496438713448119466384230701726998234631840897755248442585987529439255166301101109108254488878652406369406716237815580438953372554859263008047341380758029113957462927826327028019386126172056215760725312939148364901066498841167007930599592002677702433864047247935743974341280019239167791327894304884600986322816086016967396075296439884923482521805710993280866848107384550799409345067016119916727518644412469626311355465383310246411018422894731458803680301179606207171230952275107614158788070743819015835544428270975684829134246790662376566448687456631684494046459758281047795118236142944933584419477122484327088828083923306977946227912763809811286896102113050320141720866352993689384007811537274877110511036038890620261689540408441730533620781836952288584906308796739585763760229061182039760118066010706305396006583560870754560180423092326881837549073040037963133204785993342912578509029548054831929117879430453663849505044128242344694610466611090599443998970508507556980969304832429128477947106494062355240081729719779449563252772414856772890498738329353938881210301534219368180944511851084236626136420301722196447369218892104927041117320384715019084846684751418687124678032128954551020881480059648626625557918515649171396208222217827794725322631412716339044011751184656023714051561248842131847549324378389519602125736885085007755587380585750536086443427184127479702985163135279946034415437640821971609372493769966875280087362797530979560123207245080609264947042195556568051784150779418432314536212651113436615776410406427900588480630787508825664997272857341204333362354743640339798078840558306745789659026376994634868825071766079432098945547669882216568103814403973436667336656421814179394185082166881858527041068719085641667822590962913377771471178962733845327499434911085925740206209343696849812883527374746248752630744049246374135177598416733411175310169548379490639429154638652623219797556530217804449382089934476904506562787038204684098640112033477430178615853695386397586906973148161289446504340324875856269118049480922668291758456428763024408306393119102094937086)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [108189103838,17769480684097247446996838121354975,2535602259293131225981238654688,360407885777173455335116010337152828572208163107804536977648137966,3525934928721257513478408779503,308312391536045576582018802,29518267666326742808364,233350577491207153644255022,3289473901278155234395406168046126419922856599751617967125996755629954,3451282953247902975454951291940681219408012698326464417945475473094554,421299389569790550674612971415474493312662612531474235361919940529,1897362869031305662490004049768140623536574888538307570934405494951290073880082371,68085689030624095183297002909418386810081508320138100124865939246401001752093402044012490145649276927]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1560373242735333929026349390359446774127059060378201612729949538272370001568552713539730792932878454490395683755682222095975749590300242014628823352402217332323302369433478107363810617865869680370919675667245601441555103654356546129236972983868175451944496716972123235392601663215094416135933877112119036838996999780633440430257156287313890610152933009189244774727061954540210220176818489756823177155650297537017913722006046434181381961973473752115581503629878084806741287935670818476882569709928441517331172138805312246208896129904555961673248687800355053632744914936779894198611915712469222999070253521185547861596464736399133106816398357264685370273751694471446261366498500882453306149203102286769749208815905887852676083832275623653987396838997337876196473981080158506875806389732584636499304349832337310843701869414360387063900595835319446701846651058262873299865567630890322794103042929072069616059404299516173625807585840470602063373455469163111156355225675017650413787754314705539695372378280820015861501182570426654610744623322423414379838845066441174731102471566248586397409887518899511192124414893258468727143133682833900692653026600385849386045624424867412515206612492641309925841534378168868232616231646836528311850618789353913315715762724106601839605533309911395467913265905736118386072137904989453406217936882092333239261244927545871031521909401427376032165067397956626476093678514457708622098017059305168124245401138480600244987596365568358724991581774214157248751895074790445286855943648593199986359639193070793591628642859527090868329577650897587867663849757982850333621246560691040495698623873944644809525948448875118361936517204171110608698548339278513404108067998304045087556219520780448490820561926172403570670834190383924186892411635638273320912352791248443384685780182071436916008269983860050109678742459020448501357265068254826297225094472709531325952119529531556832846350878954040933434603001867701504055701210161613095622313055642798534460465817601261331307779311770766599140245982648855475912588662559556013514760516382208421748466519761920003060822831475467035357465333277733492590797119570146805052037233698765086426917121582636446982284579797763622462690813750446813621459840633507716149549360976852179187626942650918959263614611537178397388533934997741809780066635755074612712396675702581288129487056116933566795805328941442188938383470523343351318240570748948850433273045686177968614417770700995218371748868775598694283135460733871488083833133183977682825868581109245630015903857546296116810873233415015423425517776935135366052219392323219426218592201848738203685768078982586151846814137476511095068537176802030121744503320869198199284945155313509755729485034718119602779464653619419380831155432192250258588056850667437533541186900292409236)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309522645611292308568750146,2525695111463248951900774840389,190100293683600364851111315795809744967,309522645611320895871072347,2535609512847940792177636882655,309522645611292308568750305,14050798091643780062464313153227076346393999590,1252323525821113308850080198654436314692026,78432646458880715076033638846721898941,84413118002231678505266880406065494462,28272909954655138217182450759367033339223313405879413824331365809786862041,33207742636835680074203,80026626587467589949715435523210621343297518320093,3545741969645007531852361316830,4522025277860919778,3477194577923684835,34831632655246777530853,3440877671008909802,206051029296172733480382612589713799674,696978715322273208258412699375977609837051,3405132584228633084,10299507548386597731947683937949450018177296741298154682879]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3940999693333790509418559972000176497148079265607222325531197983435287250759542838224125606641926318014036250583379019253513654484688479247640935286303351072531709363160735167096487664345586101118430146549191464444960710252335921865552987795640250398325529903561012156376577220477209694481134450360607050767280746592229046118467666352698186842815161760132033605259100942958126916448642338007114613218434005581389498823617399111157907047970576097084080866345662475354287287668821845343431981856503189212126492370569056729242183598578444785661413195920525424727184729639194886054420509804831229532023099643147921602854413828940545499616364692032948587287781180510358750314742594425968808998926070360659691204903522519992201061769100108382686247913025971424807279850081629011926946055523872903932850198110367236324246143072521555142156583799145953110552330060723023983817883330659146184810870626986089517259945828763043595486834653416510653102966296460103167219584637170558270089682198346812028041543897303292750247839339545864398532633096163257619482156027775231343014075840859172425483226467216917586598574820701853633203767618204018968844449588698685725100606652734662839047699266385492490587994297698880116797920265023737886914201957520615026516427530068948918473159714515237969477834105229967025679133032761531115562127476273556921266935893699269201181877295015442886938080169970344326224044890363004344300396784811889503593432007898337903557730493175127573130363339004804657997707272160818395904337013545275889887439471308254401786666983294287648142656883944216752710257912881969538530109711111212236934225185394039750956620502891338930645404252700101624707189647394521298835979781618387270065618569737029749895495267306616855476562842484166668515717779090605834667909083748935252785599050185303393872504225516194144388443464684326792392129040648816751381763719366003258037377609621612436786495991260974875607884522287919524474652856757312908061213144679786605724967701019175686863654257725620761922629639482221988218917052199254656817492151825628784945741476514754656184863763895306289721964603059631403663973031634185554867996982141917172874831515108827902447001551500849046249206222666402174051575752198582293679798240887160360213025492599773388362515793389394843540983262761121628410629385890359073232827367759575409348632834132195069418681219956389021454263433469580648214523349621367408447895095092901327783813679723410570831220148041943559608325632681218141926024739545216461325437115086584309484640242470366892782803489559921045165446734654563333313992141689877647154684787239203421995661659568546135521798377667671716292043147019828639104393464678652766314114901638053435539130879020977594875833079678196807653916716974016139517058450141212129621467501874578427646184528544823320659871026643812841696353391199929060)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [46773628239753619989043458146156486531266333030922,57850286539813209782796,3477194576313596429,9768875315853869774269627055618291970056534544,4558164037853526567,3188933404174858793,3477194539537414699,42185199317174211061980800560624610937387169163604707438668506826762238553,85080896432399607639446655659763579483,19473282345565674107807610813954653,8430699894967299388165083233432076328887007841,939963327832939042374100301489463409445896337928993394,8386168829587821785941469304922633208617346149904839883387,3387146614605051960194824256125,2534746750322791214436010872547017007073013452624150137655623476437612726961388165,4070501601268664959395666344582,16950243347468194115653557255138048141103118985,114741705656808581752764157055650083207239662287499,2535592586705766489045004106381,56965455423790133951118,9087004830548429895833728833829522,3783299521305176830842949810835,25962752021863695313052503131994772,3070273862641348312204681230997,30019224103154753232419264168442519,113023040153,113022515870,696982703574227486887171118535298458204833,696982703574187865551030903098822479788707,19554580369218378979874963997866662,696982703574168051256699809261694903007911,2535592580064073812629827599017,3909590724255070890,1137515968105344382965258112406519603320772107127143083,374779844185467209630333612,25151356648454109460826506562878125,9006469462597277129992961671117489,3404994012745972404,35569520432581857262262,120899075936034176599931576,120899075990083970003450553,2535592586705838553247386483392,17038918253233552427597589240424834338576612039,609138569198281,101554786866472840134736586,295012731510395413407611595,254557546984997085940683361704951364307,30992789678531565876379086517942997,99601332952,28042366043818003512027,287758586387072651260803814,280504883805360293988743912,287758586387105640100346601,31141418925040334650090,31141418788700892805867,2357317127804789675433737370348,309521759789248011384404717,31141418925040871652078,20690524067296429870383505266752242,2466267944505767139667308821235,1355845140690974540594698501302446861040374,1862194608564346372147537093860866489563902,280504145665282388561967872,309517775202462680950520577,309517479982376745077553922,930964861716930720564104907504117656496488217524845325,169496124072522344049376725302693575445,309520579431865049446628119,3723874771756449871246980299545,170161873885478352181023139169133574939,229719520333741153487633180,766340952314009142561337162370511397337004487390771998,19798018802064361204399836962634529,2466267943620287395339479825187,287758586297000650121362212,2297889961289993362286306638630,287758586026685715627326247,309518217924302857793485608,139584156473190530322943382098342048556203567430447,3783299521305122776637540645682,4053664119340809012,255111390304719586532735798,255111390304719590827703096,255110504752891269138299706,538783247907644,538792912632638,2535596212597403075311026453314,3909388382436473668,538787543923526,3909388385120828233,3909460959330712395,538792911584077,3332927624226421584,538787542874962,3333000207026240340,3333035391398329174,3404862071351425881,3404848875600493404,3332927621542067039,309519250779647856441178981,3332804476239756134,3333035373681589096,3333000189309500266,2756530640375397228,295005056800169633320156013,309521021757351071120636782,295012141034544444907207535,309519250869919995003681648,3981597725988633457,3405049010607504242,2684468648290958195,2684330109825858422,3441027209422125944,4629977526081436539,4017487967631129470,309521907309153001846815615,4305718348078332802,4305718350764522373,4017487970317319048,4017487970315484043,4629977519638985614,4629977526082485137,309513052187373504032684946,309521907597383377998527379,302266581504034150681623445,48051862422,3441027207812299673,3441027207811513244,3441027209423043485,551988661926815,3440877673156918178,3441027207812037541,302259497161586142177213350,39192738727,3723998085879579574934149282735,499217473878961,3008725622975839155,3008725635861003190,3008725635860741048,22433961288877906836410,22433961288886496771004,268413411729680579263413181,309520136421721925729860542,309521907597407572891483071,268409573888082164520532928,268414002115584923433712577,309517775202462693835422658,309521022045592449636383683,309521022045581447272348612,4629964325499452359,4629964329795468234,3909460959331105740,3909566512447372238,2900529283439999953,3909388385120893908,3441027206738295766,3441027204590287833,3440890865148443612,3188689286016154591,3188794839132421090,3441027209422650341,3729294964137343975,3188794843964324842,4305718350762687467,35272498801250775022572,287752387290181791840156653,287752387182086604690242542,287750321146750349220461551,287752387290181798282607600,229721881805248148834565105,287752387290172995747134450,4305931677227498483,4630226034770263028,4305687561752755191,4305896475404483577,309517332408529725697309690,4305896475406646268,288967806904016967266974719]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 389283758992743969086245936776660743719718630603779326410626214059548179118093565580763580894908196449825880771977325752251109095027878376926369001740926629804926042221372301375635346054314517821454765509591711738443615842205633207228933071478755068506498934445675126653837306692181772933460414456010566154766479328768848304531771963225911070837053072128922811905511821138323354294788396269410410903677903542540082969741681608159467310450133301683007051515718301871843033219635709836689406749849387407446954247591887471445188783992261742249342299654698537988665914708096803069164174042654949128416644851608569856004234181198300839213282636595215054769455194894630673112630985776336057921702852994749898624281282950822929294295326254952226126991626411699855224459002153287402805294596224870935030504738546276457378470889678831355591204349204546714919254283958844672273220690189102575883111017731573708872656452921613029320052789070514980279642505711892643677970623578831368685179119498217172934733181303455775050962511526489939340998215168653365117773441159225253039790286198036252527159827373683034800916475538420490807279026976087087220689327619116698455957578132124655666643139710555801787958752090485554414591844082811342597484099188053746845811190961934018197545778087354140288897426911454035762053147258558950037642070388627778472845328997358520184042832254727965851711929569182337728555799522241445272023329756858951742142337647141839902246397697524152317980272891138008977375560567046168019630005586526442615601541556450538520096796699181220483524174486106817562637171165400432862159271186408820665582776228697856999489509315289873485296213490661244846378256341706181336466145064755078416472099860379545301261106723778004986486236843738676047239648650718453182147674121239474048606209695282685667371059259266586380694495224874155361587628537114724806436403383932940483248020256223589820461581893816156329903878562873715714351511040443226921058345301210339283690898732103552173063677230771810209489246891015108748338757344958273548377387724662761238490601937903390338457495792255405244070013698899028800363932689783129893875223877172893799336320324015181537319759911291023337288206837072414365484344802556429510412707760484628044722446620552596563245321409851429863877425374467257869481377172665464453984908708867585150021846401939770156442380205886206128420539408228881120884165039583614780099265829974138138627095426644369794938339713761296332068838501308576379961452034353134335977135613679275345516253998222808398179104538760859685612559160099544643243224215050496857983566415137618734192049975660071265028199811112681758286568488445082122125525725501132387659176358402477843499131949099000063613987299279179691779429576316236856958115769489930660544153080286449771907531733826998987363445724900827273636288617519569304815689797088151677523005129804807021594722728024812176387748746314072762042003861711677952083316457319121277972558859806203404164657685081917365789709236078604333501027576502954345183175038203374070778388200153289703113531218286519414293093780278926880661906709430455930950942622734659906851061369982052837175139539879689023204691522075528625820555795564544544125161654107705709072164270160607868384201367557539758193313595507272031798161090255886380562976897626896087181122277280707879116635711582906467648290966925117037686723951447267629307206338933653722623299739750826727016178688196089139720665306669016720169702891866740266904823943156969456911936978186820462057028267862192075006545276)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4305953672291433472,4305953663701498881,22876701172049151769603,309517775202445088764476420,309520136601859309996358661,309520136673969689182354438,309517479982482315373722631,24795432762900789836810,30845982844473566051340,223676071791196132978899983,281709233787411594732616722,287758586026756085176810515,280504145665352772070095892,287758586297000658711297045,2900654627765566487,2900637035579522073,2900637044169456667,3405075401034054684,3981597729209859101,2900458905568951328,2900529283439934499,2900529274313128998,4017564950893378599,3188794843964259369,3188867424616594475,4630212836872174636,3188867424616660013,29517979400753062624303,4269924866682534960,2792555040958528562,3945494137751419956,2792359320372526135,2792555033442270265,230923574609438721526709310,230923574609438719379225667,4197796888599215173,4197796888599608391,3765451322224032841,3621327334833536074,4197796886451731532,287752387290181791840156749,3711282790689389646,309521907705524752689806415,2535586532924921348221964860499,309520136673969680592419924,309520136673916904034286677,309519841453954130643532886,34831632582670418066519,28042041646091064786010,255111390196606807196777564,285332469507516692287601757,228505427822304283288058978,3441165780369030243,3404862069740026982,3404862071350639721,3404862067592543340,3404994014356585583,3404994012745972850,3404994008987876469,3404848875601017976,3404835679313476731,3404862069740551293,3404994011135360126,3404862071351164033,3404848873453010052,3332927624226487430,3333000207026633864,4413943299880664201,223676071791196135663254668,3333035391398722702,223676071791072987676589201,27303361114261061024917,4197832090420264086,3675377153470020759,538793987554457,538792913157275,538793986899101,262366420385294368247561376,4017688111767108769,4017688096197524642,310712679784986916157439143,230914424916282972291710124,4629964329794419886,4269685155697147056,4197618765568097459,4197618765568031926,4629977527156751545,4629946733313408188,4629977523935001791,4629977523933953218,4629977526083009733,4197618762883677384,157531286981196628186548157685361949900,3440890867295927502,230923574609438721527233747,3440890867296451798,3441027209422912727,3440868874915888346,3440890868370455772,3440877673156394207,3441156979443842272,3441027206737771746,551988664089828,552013628587237,551988125056231,552013626424552,552013628652777,552017923620074,3332804477581901035,2900637044169391341,2900637035579456751,3981454775249943793,3981632903649836275,265987294922175630145371380,3981663682459221238,3981663689975414008,3981393199377562874,3981454772028718333,464033369701630,2720497445846859008,2720497454437580034,3333000207026306308,3333035391398395142,3008628865952595209,3333000191993920779,3333035376366009612,22286315170952791145741,499217473944846,499205662719248,4197601170697633043,4269898481625087252,3981663689977642262,3981632896133643544,3981663682461056282,481642735615259,464016995138845,4017421996933463328,4017692479478250786,4017666099254410532,4017692487531314470,4017564948745895207,4017692487533149481,4017692487533477163,4017551754606361900,310712679785004508343483697,4629973125888490804,4629973128036498743,2756535038958845241,2756535047549566267,4630212845462109500,3765464516363566398,3765460118317055296,3765328176921722178,30846685441210545356099,4305962468384456004,4269924875272469829,4197726519855037767,4197726519855430985,4197726517707554123,3044800624179494221,4305962474826906958,3711405951026445647,3711405951025921360,2720363305428270419,4089706112112344404,4269658764196855127,3404994014357110106,2612397857966013788,2612402256549461342,4269863276580846944,4269863276582681954,499223112531299,4305808519037664612,3333031001673383269,3441117392730275174,255111390304552434995248490,30506952683683298844723240940551532,3404994012745973103,3109936302112919674937719307632,25476598186909184560250471853768050,17120235596810344426089259573394805,3404994014356585847,287752387290181791840157048,19311062682817865342301473676672380,2357292942646758850787544350077,273242325795597270055009663,309516151240254724755832194,309517332318418141604494725,309517332318418141604494728,31141418764507072642445,4017692487533477263,4521897732362550672,2535588957124024157809866194323,309517332318418141604494742,3404862071350640024,32026574447600938794394,20771604148206500149117485887536541,3981663689977642399,2089795128677705346631693974950,2089795127497077598159337930154,309520136367678730201415084,3451256619952240967029504972563967319787288897664843785630204931489199,27586226269962689858565979924741553,190097696554569052744184814922351066547,360407885679057820297564376181579634196760552919889645937340857780,14050798091641102467433205600918076169614081461,3404994011135360440,667519686652966545288088527018457481931346057219947961,2535596209497863682172361326013,3404862071350640064,255111390304517250622635460,29517817290944800505286,3404862069740027337,464016995139019,1361291650618841307717754821739864920931792,255110503816041381376441816,2089865254935396905667188440542,2535523666421118062492677783010,287758586026685711063924195,19148892524370049631392208384966118,2535588959040701918089651305962,261159117410834448513121778,8430378667747825216819645304287207549775527411,17038918247247482632209857354798635426695036405,3404862067592543734,9768875315852977288783622500391910554773372407,1393962083591657970436520120419367412448767]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 84446142087088060689128412397965044580438321571080841325458933382740824887492499934418714372469412328130014985716017904992774709160238604022955451333709167168184316665571927197502502155824635299419825770168224116866761427743469746806491607688583694412346841120007529998487770137552057575433997314906431230737466702785262100858946132419118471338427091557395362179392813469312474440514027043093712410276487309306957263047175911002132224589687499623070616035821289497413163362343284733066559877723469712478527271183549387258526309636603825337273793030091817939792113103550105586532189332431189024141477458119853075833137263437504779506254137390201882643269606205454858033233140859036774996066686374615371570540873154579881748352014549867165417618940655776021462313920543399044156345572489077678267906046811344380950840233565444511659116635358010204008368535160011968990449518819650687803122034198112854076848919726638424941080960501678103642376727385042280088598722317512410118323644319847794383816972867660270320528485664668369862616510458853608101880581384085527452824627715666704586856653431144749726148402248148919796153724087899132158983418517170719962389322201725475387774814902735016485024876606994234647400854539890597534190539131605237475961955570028859021224280268313745315833117183360443916992861577854528086712637614782699344316002380946981158833182264154025288619074455259562167240161021343000032016677805630208416429372305124102710718214296005275118236031718673172414440845333379711556486285118538659722556077560833989142599730680448198184359678154582056944612494591516046728282176896707997440260510620471625634713291922965991707342912052259826197707723765089155859223764365982366321692838115868294962691866742981281822782005784932098261879555816227818388466591910362462306490564113207618870541425199575821681985796055597861311177490431780091473787935204216971828309136242910057365467016844075687472394872896698929567236133529052673560313086292194176429286903062690596965178332377621501536990424748586042838497505174833056512012313164017662901278851726334297654108460046654754983348621117172225961644974481392710608159498826813326311925952082831148577971366615040760815434131117132532559428858154641316511871849243407235104721523851018822689914013628225264241265019506857263728811712341258598628832434024509267766966637836887680886435049068925474458250414052440356098909387867691070642314877107221428778452707739167080151618599627428778878292645045740127217921625759529999692077724513438957809108828427803403292337903583097035349037822279640805067202921987148630947238903325404507664569336686826882217747467206469563754842388100051876878198925782344371689830355594152135145709155032729968129767622550364902849974835671851281188690472918065768322673898402919896082288241447134523007454563984243388131862538539827846164143399620020376899509545237988425377648273570112466894478031776047013870854344079658676125844520260939928520717002523897964281153865739184116669375027650263046285874491178541096041620722471258990475082483002218922977877562450827127139608339865935807940232707219950551099075427881481410908441107004253194690215479054969187712399739824275952696388069656088500505238195770095741613712412895227693602161687904959956137821114933945799999348970749518855712057109821745277677669547305999504982466429862006623187492775557261727330981567965385497230738494504805637097831222498406594942909934624993002148943964591672357465792531287684213822566036701235635066034778159595486699064293744329250183192827036541363486024444576423681597076945201956308523754857701175331161370808979654923313738382203306329710257982355142342904256510)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [2535556308008687688594789940742,34387469458657462337032,81122975822927058014492321048814760254728399896081,2535588959633159713592530451986,2535603463051484207896172674586,28042365907478022667803,206045836355585378224356339145839984156,19797969259068852521725497854606880,2357292942647209226145323236900,1862171343747461118648444225442476274466343,930964861493596565605001497168629137781083881967730216,158852969029199059879975741917513629226,170160575613172756316586207272130985517,309520136673901510871498286,766339123697226627867739125675267390525291000254414384,19797929663123696977594531801906739,137392573159365415312520490496597586887562333535802,139582818183462019182924580260398727068437694070332,2900529283439935038,3763566225299181200210796920384,25962752079892577376419072032882241,2052664329748755115206653801986368585317962,3763566225299181200211601440333,309517775184437295378808408,115168231094,2535565978825056846473212083897,145567585764124651086086504213002469078,642521572183222312864880513917073539645158,206049730578229280672846980363557879581,113277796235963652950721712050043951699117758562078,655578125004534496868068847806141262470358277030821665,17769480684097247447032042894540584,267190907484909716280065833,3723878398533872699535383084843,2535603463052889469532605988652,7577334487177416436945142391044280278960620068122720616254,360407885679036866016188905559161455575422075425840358053049450325,1822441183670110169463532765014,145567585764133114452897891942564511576,730409933043614870657964956800491189279234935416045404,2535569614458574141591336664925,108808341820198209905672030,14005532277671593440627958146633212323527573346,154865366161579200798224777933210763109,262367748839148635733114726,2535486183817751905401205374824,34387469458659610214250,102820921195,2535562358689038393856700071789,374782205260624452956700546,281703477538549664532283276,20771604148206499860887109736349606,9768875315852977288783631503303830812706619345,208709727993247201168622592194142781397,170160981400017739494110209199653797846,9768875315852977288822317720061529470974967767,20771277306640126298655609104318425,170158303695995914638586787173624430555,9768875315852977288783631651112003568355131360,29046718226213709979128291342663653,255110503707937394911100906,9768875315852977288783631503303758242523267055,1017766365622959881173091141231001520238059394813837301,2535523668783165995058103533561,7523472902542350500130845724842896431593345204320100762813202885674887326278492901660379023500827544626544639]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 27252131940149542244052924464759627618167981404961635995161736968493398621224231978668474061501446266752042065735706255020905969404736500375977093313811740442979393093780586381742815843056561565173949275229854197285598845908493995610257795670495808980849211064490173966769031055184430101662281815452543989280866701354847142965473762049734041825837241026171319076014425405717013026429462922973906406074941953940388177665958365889236642379736052607216724684059585540718584980106984951957947970818493346824167148419230007553928159373981226205434388797599074949479593940666153542133660958066931522858029101496256365094309431280564306918639780582968129968886695625337615083475543471565145207333366454494839031194928411686882312901950290919367292142872331400652340386661640772159206649601666407949278229882496046049582394072834181386127204643618288944995625504607987345086630824026959882699473087460994004448607576780429342654444269901498832657810484979183140062988973218722549907934197858064889061975806472776802243177584260873490692722263511752684166087217797029460361176524859060093076738529301400300122411561590609624702580689062290549440592289511313947020102812661186739342737253102149457890616987009551154511828312614994834637761332440683490800553123058320923016732458382528864870221137881433978180127715859365634656308542848427306016638805377010810282606421577419518772666460605504570191099456342899516295913287905377387132398642827840065451279593851178808116326550542609365952267289657011212890832970776854910027546282014654491722748029514144723282444327863995358771326146802703680545580303033891070414923783712339127834771244521683635708005088757223919969557416620703813750841056428909422112915182503324172500694474558718537031345482299279898412840076221719218274962371473564642920913848410910373536702047309580046227598512605483401503660601641387900109982740353534365068686850349861842851428859737605293000513092994647934763857294924011417834023655958653065054623808968073490192744938938717199965550763474780107007374288414536757978166955056785379303909825028787183757443962073559817937735784438125828714302619516074331333290820230515049555226224946142752046322823524572870011435307903791132837806894630193848314916090871342454892654596787786023308597412344972889500475661131326078045411832061993138868712121961200758179296433226804429834246222823456454777745930056133296979091538493200023050413095956943204854095814811566127279217297010431130947848681227752414385024848891769014072427491454504936541384886397042781730547663176529697518016673299754209014198469672485190998716684896652654159271156573225991555207543140808413193591748625340934917358204012519394205458325956864113352986336801684235166868995972453376426165430045054854836343171184978753485685888114226174957307717858428420862534022102869192518015857049196205224645501296828574709484494271898571842320847553669751374102156467222012021841851925535640255812146182154289523303082464685379550531043119698707710874428283697767296643865940475315092598686655213152765761870610147456450153679700)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1192489662579709141697220642493134550220867,93545918309554802412843246544995515911655815790667,20771604148206499716719142954352716,170160575613152197788638419115398021241,309520136223376589712998576,309519250779647867716518065,1192489662579709141697220642493131865866449,6277850105713122067885224160342673334070001017808817471710,237951202477067261623241014717791846633,116932887617129755614160934957868401978424217518315,170161467959945384217607534426012238061,766336931667892460244635344203592876491955675860254967,158852968940057705940721918409940123981,170160494612290982733039075445945352549,19797612675508432251159261955670386,252695014675087052560384371,10883956146545523802211127737694893555105808873,29665697277200490480107,269620861611613120650822124,170161062519752636147367827456247480818,1458676920826852109666858780572052441468988429317835555428373211089233594109112083169682309631]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1082776319484263746164254452791865005559977245574501704420464241787568866076657186966313913559822599963456471534298017839013545760019654263328284032274921283979563846605407166930075466601804411283024585467304810000086875548119616471861684644039255307148345794462096780666807379412829358101645014584153396887734826646133044192439005583968201417954851843573766384976368849623700139180525706143938622729679408366717018277673127295429651590052701137450373027534420280873008631568720803678894880313433112191557979452698988582171274464582460548450208016035517481351191867531130922898960770573386962961051056024611174770699213072711572306577969616334928506133650749952204710646045236041584502270604792088589470963357077202863341467250277718032868392456767469710213407235960890654722201758107617558421730791774247721603573068910746998249169662090262249083984343947303187654549911108175727900675113364942507676380169582142049610465263874380530226941065149434319599375835780445153569371360182839805294372202864884360553235663055543471672605425155559427901185477690825750034789210434928038435973503722671067371054810116152425718159897775864239998268150721876812111627360468023101145521609877919923138507326416426573474417358115982155985480152794540606290663024149881312121699128085386985665123924521480644646687151273668667673786949143008690728833343694989826025562321737164802768268602207429009992234134666542001054191311792055516536715493345682341406586068427529338500810218239204204393776635759610753718415326404050753832857271120270747906259008324165514782283479280920815621655050947318992324383361961499208922141087362674235708506819795303029504536482988546456677926637525831937671603852601130372988453304772216781465523559532100197615656080735925381445711224390804282167238796150622318622679501749582408776267627245311898432929737677142845699309822126310177242762434600591595047398928456121416676714643016757597488114279812747725699584537550875044835716604033936113701270009163369551413600801975576689811889753912244835762793790460882208616158327871974526529997175875884035131121013098536536450170958253657267279103950716910489130909195280860118376845949326006593658261862454324620264591583224186656755845064705319703837523634618854717300749556435788307038645711653048764251196316403234544143706864533615197048273466450360076375805745027190537320538403954926119640828639304777586817439869907780587739642855004653001878555485560265682059329255928259474008760627986026164985580536861273899854702695281279035638954094343141430604199750121491083438398612414702029493068764531243610321942577264335962334985254956321885209765462019936859761143454116963594167312373407143856859448404663912779999871403189435561107383459820699792750403960546338590852555086101969446984768944959514891894771003821680234038271441157807475512576572)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2535603463052889469528308662909,2535562359130607268531559875222,2178960665562047218889392013976,17769480684097247447032043968283389,2535586537648440792181858517758,32616077573839368635135,3109852876785516261938761745152,3050406367014830200567182574337,28272842538330612282427639739656552990969707031446312284224060156493579052,2535603467037908793931378737965,20771366469761225126838818269315886,34125685200089013278008080614535096240280599462456119010820778586402603839,93545873664493640878199014169292569150002121556800,5370496000037146598337907308392062226573386373966739686212,309519250779788612722246469,295012731618481803659199302,43995103232304304933584138000630484562210324278042739298157384,84415876716961412427884176111985214281,64282892266360379766556500283015471456062934233487083748344655,9574297667064659878285155727262544,93546988816103059577860400883788877511321533268820,2357267555795653296298357343062,18778523406624804517959340297076498156054201177,14006555869632711227569907245027196160460473178,42186426132983408538813632279437375886026764449661849793393817484092228446,696965418741909699177306970215297899217761,3119763651097492908273139467106,1747775317402302949560148850773945526764397,2476135189960020289121201898351,25962752021863400093087530717987696,655578125004534496867419820603553058787594244469965688,2169126050772260778434832581498,212691976354326668738158339175711458173,14273669416717229175973176833775389386764403588,30507051718885703715301507660006279,2535565986352481416028188263304,85080734133492978034189053128392852362,19311062682817864531690915555132301,8386483150361394327873929088512240649202061757536201622420,2208749815979988071151002141592,302259497017224630209758105,44215152809978762990677700075650505004337710252962,295012731618481815470359459,528250958003339443836678724410670070538416883773651262782347035591,255101058830830078192665546,5370496000037146598341895479335528968903587196086835364812,2089872508490602957958806455245,620406645498006972561367561284005587381987608025548748825121670106,2089789079030408243735193142248,285340734657668019961611244,14019101697945977017723064147860846248188243187022492361774785583385932843897068289325052986278911]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 4989375308653350500938591847764330469176419761704000412830555382057233666968330216238543130755012329160499639086343182920227230809527249447916262870426985283874978821621359962589407018120224729572184587579506130539197505192604411273524510075498805559558752274609629359907940716544289840683220540727225526226334202419026703955312684561361934935834071493151776104304887762506275570432118353045211163346179834599885764903778447086602223886914269915328508725633367321075130221777586044084310100266478243293465572837601055636865037202881634736547382707236930682666788692655209346920333276479480850254620178696195304116519164477413707012865698809347807559416715552041902230760930917272890898356638811183360739601658634980699384454408716200972687844538760093632916516962573682022996417783639011111096558449827300090044989030347613857754976412085895784220668365135093930243430051988057242884280749868718110642383540636552239840938451658629044666997515723985036787101468568548210764040766690197806373462944403864812632411722576546274878421537680454507351861009522439133778127861892315001035555178991220601375435610551394679795712692962222631326164980579407504651034761193449610309591688017403780486265550596258484125532838073005121453296224675487109425331662493713585701687013142818712981006421210807586415545430946174235731428025083230845889499300453373613142789687831266205541047859425724214075959107750694049030765938159110944389720974376997870350300823031783093951219043649516883580733075367756536483291128153760788346896066407578430191749813727412225091466640616316091940572256479631804319463650514118199513321551965640508408693443888865272176046743297248983141216850428640574424764305992679030891188623504772385212325569260723345478037341775933642099542075802652422206543890613805097058998624380333797971603498459399916150963752489694978945203738431809420783902546742105553188514204485432766812990367367331126782342988582161845809365829807178125204198730488320402984803541630214225113949770524606345904289463640642120868705375510325577259779582754072147623487503488355386930658795208115901603963368874505472993165964115766441213727211614102617480875606799161020968472417254287976292972202094860571020223491685598697369339236301608281435441286615509005982642119685644333745016763804908828475116811229293179498856127021745012861134995958378627762501500663769254492824269331665134613015453743733874942717646155549410450377255209005050267597362592707241879467966192741272781624575802911857142702608553857233458517892204863550115572616755727634313101955161950392730531960482531799575960995730468143785927188313567794062651202472684828078278968508519766805754414860709695580159170495482054860520974236318109832613974769452339555907627176985179643298064552487753784192143480137259578181456134018028268758165680364428524762988448607515004714954895506982457953695787314327364696257130887390648623368239923807181796963937716975589955764176871702290872015177)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [5370496000037146598341895722724446627328050010218956735543,5370496000037146598341895722724428494768921361883226588217,10616347204163156324515122134051659654680691771,1328619228268290530752143922775737203049533,131787672507960654454932543,655578125004616168626897777105466230157145888198116441,17768876518576696702124718902101085,25962752021863695313032711385400415,255101796790691407401206881,1676988607523698393455331857067281700602982,287758586026641718786081895,262355646910292372688454760,255110503834064577858389100,13631433325325417896878867905234029,43995103232309420457157858793828457454864745717377984034129093,24186563787856858432194489284219376439953301794230311541057754572455298260,2535603463051736517226102473942,6277811193232028475647510487747487082756577508402981127399,360407885679078772385037179239042885769142907534974104146839225613,2535603463051736517223954466063,421293161777461056212129268591481553291868217582357738382057948443,8631781225281587767645788570870386079920800068286473585955,5370496000037771051899152441394671133575511089232074392902,1711237549198295430830283552901957302931795804210873011415447089609196197752205748145893557613,115098963622114290957009255160314224250896265266552,2535556310960238815577763890558,43995103232309420457157856799012710007423744310837802555033087]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1114796751973016505043206907209277654828427400024586000164995535016795402600929878775891133618306800634301856083498654682873035987192464191540637758662295910822824841667573209841953979192865520792737081884002211747454201727548233348897539858997406338944886577574349592523091857922281847190839404531600821640330601994210978336772467455587541416590192709945443197242578251581491525385454655131509972052269988146484315486530935365510721466222232654096912513666083085690779404618390933989431593011555014595663000310507916718141976990269957264825424085144024051275849570240009905435734171499637421058805655476759125163511708406595603340409903753497727216588310827231188300195214777168387386047565479142327103732356418768530095010528241377797402519917312182883310411895626326717354378079802324642175008185261817111734202165740405391375644121699583234588088714367315435494102411470141712588166815313204711923101276901700027539537788715439836435381116859861442100964093109765955884742013387827148618675171551566141096524730651050448609877796612752316316544373131011831805923262671966470125092524473821732671321157041168908308881610332773306165615286185785578007138408782104911172253468211916317609316939021937631213444450095161643465664230699731735053215773144248171416177551193620714078856104200970991708774662168428002081094389174476121226312635595681100688404912555819129321534757710436337843228382538851515177391473274887015923423538421846669300621928202590916739877609405004544317775371297578066273896397174709472772124053353270529100548898895527032857464480491376573093918750486890986067669435005058520466538894893116320389004435061212898644865447994504278092011543203801828514797790418263383148322735112458475869948195643824262571052071652313256875291724311644899165193791925581006032717994200337012382853347361304036592414646789512664577078634367662506496214211001211534944812476007119198137321939238801239817431892133958815107365576058575526435723691471556489713626702773299765014431404990079946046406156336154752767875575863978816693135771353572364891609270441006208717604843616683325429085292625121063317997283824239761189596829351974135049440136061213936116862116398750754694668456418882898476797939850713019442719088905827154990319758033015687953737790785601700870729942443170953553619561095699412474445969997125467353140268091436158390390691171781820807290360507394572593594823931112301931059734884135628501827024575100442760934336753053642688254941086234225692576506044037412728912658426618275787630344490427715019098248212881415030861908362995678816702345149925323650212493950234330541397384291273426555912539739358310440539163717095321689688964153592558343257440898063373418408441148014677238185602781208057814246951919904481152492925927917595057142439324706174254674690419165572518774393707991364003239042684)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [360407885679036866016188883778429893823241323252209809889478723247,5370496000037146598339901556004173964366282409977125422884,2089865254935685136043339630459,2060125674902756505697456703357,43995103232304304933584138000630326105885295749367556505225087,20771247559810670703081429056571266,28272734670568759193800915497220891583413823459190840943602322659836053384,2535603463051736517227176216460,145567585764141576933635326287914354578,68463436490493846029255085895156418452,170160981182088304047273368893250357142,84415876716961412427884176114132699031,421299388858607840274929395391298174260241242464887220097390626731,1301323521556566432948277552972352617531316,43995103232304304933584138000630415272631400788552439571564473,25475964284228668315065507451946952,80026626587467589949695701023296302440895789025246,10304464451482188981087557903173608,1148916234619360879259070972817462705211377,89162127059525390836425188189366459018546995152883,229718043531108428878301174,710942136801998689352265808355517039419079835696890887099242203135]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 146567443713202844329152340628926220062519035482939819085501868852434711742581127384472069642155396086875388271427795508002042303107718171946647105167444491672733006401606914286360365323362107313553503234756619333630165712841960743373319038901231102011509101103481481682750393968493863137572210843594611841439848928807879751261499946045541531085159905271811569353874529857431462024552201408443555442173460873691980689603038132957235999792961762256234814113517887682547786940335658640178569863059839242734468821139239419500845503680303857013910702049887046608532072772177842128827278273866008643075014739628084870075790348395658533117194218722280686523235288179734149484169232358959012561394757503801039039510463039899124630690100560845663630597907899636791719161368974999104330917710764705990385940000559313867384479102880842171753046999836879475651363328266296829012105090389962733248754800179927879036805566611313067931986949322013127042199914424519434743952328714111840719040247181084614313841799307499198577584795398478528828291708620099825410994984975995446020065227959224716525982516504296748158943789318864775201856283898936687807959076991099214572219170442877697404015064032535385197452495932881511344133049018661036941424777032217727910060635669589860820470451672986544429225764834038018560208902082554573979946316949537894281443862003839656047213009282827772260541302457101842132549681026953219655247447422737462899046594154904328557628370428958486445769218233138449556504612680274339317142125765766096935456848675593650466359212004837308045220338881358148952188673464040385345317068761671524743772223421298668828165715262346940082437006715039135970431234603051140704010518943974474777641927454838922236161209986806587721893583765189625368471735721914779441331553850207728237716312026184549713984263066862549380466740051477998939960351928189629668395706725411566728744803964751435595456413440262321808860202291647188557751895779277956017865538983743979020436984467018527623267417420122903878765515775426072153322874282053625292161173819585973569726369090406795216081920064544465250533369371414423117203896927798815137403852122197335539571249335549567535181539484092733338299328538408074854072844777383206811188883264313659830804561477571181295532535862575406516235847002795554635800917294785804136403359601671285428820929262820115914205540023765002942958539687080877582198419850587664704511123432063087200754784086473943962912009017117163969851277229088447319935462949258523945203939536248085732383198860391180276934028696802664074031481370210258675150405892449642211077415339160538906267251465513729747188640544475758821109301288298666767724949542215042329174110794036083071082552555029565315079343373392935794978661288994185162619337303790160466754086012066781845289823901700422483351720915308123718781568233001216177629)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2238450692086798371482580240389,103972638541730896039987206,255098402031207934277404685,166168510199446301336951312432954820693,140248969385068773078003384265558935815,24647570480965761321401,255102091992534220307024315,287758586026641718785821116,205541594093038163348375999,17038918247247482632209857354906794385519364548,1709659700647402259153704159668426920413641,3387146614605051960187308067278,2832579700150223467455416322511,7013331218018770049447903706308037755895434214743970138582,128623027997691909832500075753693634272617598831066,75109252228188723651690083224048454113,1119215073272697189220064152034,8194935362525692549343813069982181,162184964318824298441115677722242337254,85080896363065286210822361660052195816,2535596212597403075311026522601,3169280050826692272139925965292,205541594093033765838735855,2535603467037764491818272770544,103893617137,3070360906481564695563203168755,2169126060070464776247683467764,2169126060070464776249025645045,139217442567224986456084294174488103643154824776191]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 5570748687706724189938359237827946894300624158108265115219117535803213964962748227785873784883228301953505595816370917758301549133894302580380924024703563208151960109442791091024314385045914675019481060138367396726972724017895908777906895219284523886389440822119989644626445192977164780290716281931095382432241510425959477762050288231602617152964216162278931448794425206080989347220816168131880424818926291454992484935441422002813316838259218529214426576037008144162018344728817391723251189544233766846000187557616109473363484540247990098868805552022330643792166152787477412770913496931946191012714642248444269067120276249731595048648841968157257476903375911802195738901228423768039894882347082652128518481863506597907102554176853881366504494810639364741578241910274716287479074961532586681658319389105324783981773462084343882340613411727335519920032723521298601217776242903527918661320526561404398398074203670405632778179249136531766281745724923213682438975647984333260565173303840713186807189679953034719486596170652026365318799252056778376693856292683632002600396616012778421663860520115714741062926168417650790047935964728993355652676789659127590880398670449960753746505460755152320864247140198634825354867005063155357807840729209017194659211928364604015148638963034353880338079441222261581617320131241090879935116306454731259772304628545805596337302114656429673521376686384123513904278188399561782322157179491576230331126505495294983256363834307674473014826146399930521550920465061299301834602702425884157973601591378416614115017169528396848672388031248166303477434510883631947684601438822198412412800362498355717323803840085154415092503754801494590492013527552651603953290709901348459550685288204909912107203227506190207904616076570643217056265536070380178102639452834737664895030875892583545144590478473246448647228224184246638092800842021277666455658323768549259863796751961155610998251931496883662803585876973616902730335631008260903962230849464769009219400490480780529627711548927350316547863848636530656093290024553911777962590518712255914420606489897816321888126894300879534509477089179892722493817902268008362654898560604730900357705484763137608869990399960837272901602253142305574579921995013390622182458978594298192181132047051155769663635988605917760139829000822431197715048600247775659501044491388340598126277294859830635729947782105484117380255143939335148724404949141395224570996430553713542469110808039370611515306057043668604103209304636318504253418686544673936256337064291002686072184616418131845309328443697699245969709419329296270213893458183655855752345411484041613529458274419597014305520576382536648456215421620548567633875905465141114814908960185623380574172593788837910260170011875434509242703093878046756216070519384079174466375174325944875973101687005276484459405605220774624610669126973902072713215465008238202864813159744731108384209694570989527851737372158269726428)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1140472216216243043829266526447919563774994682475334147,9220148751974191906380683622489332331755275334463699962379,1143465371569496742310830787747726445170276937858173468,295012731618481815470361131,24647570445781389756981,17769480684097247447014449634757184,17769480684097247447027645384903233,145567585764124651085509973082291194434,128621912960435309779213010220334829054351222131267,2069062358465069982508403573568779462789704,17769480684097247447005649246767689,145567585764124651085726163445853604426,145567585764124651085798238647109962315,17769480684097247447018832112011853,145567585764124651085509973083901807183,145567585764124651085437911090206755408,134467919509758921452027768896374546474041388976721,134467919509758921452027768896374546474049978911314,134467919509758921452027768896374546421264830843475,2971284597203671494451135924820,134467919509758921452027768896374474363670792915541,134467919509758921452027768896079326458491440089686,128621912960435309779213010220334756979164998158935,14273669416722178519724547469269448499097651802,14273669416722178519724547469269430906911607388,14273669416722178519724547469161344515854715486,128621912960435309779213010220039609073985645333087,14273669416722178519724547469269448503392619105,17769480684097247447005636361865826,17769480684097247447005644951800419,145567585764124651085726176639993137764,145567585764124651085726163454443539045,145567585764124651085726176655025523302,145567585764124651085798238640667511399,145567585764124651085798238648720575080,252571088679818113099170327308887018092,2069062358465069982508403573568775167822447,51427731215242161855541243740135914635428948107977437723118193,252571088679818113099170351502437796469,252571088679818113099170327297881164408,3050512758685062296700966062713,43995103232304304933584137998358468445681859899142437386209916,17038961821339975789274985685671830957616679550,655578125004534496867907162998780241640840756309412481,9318494860340032982552696067853501152545941911012937452165,2069062358465069982508403573562180513974919,43995103232304304933616807766473264398015989182424311701326476,11463775521707320003891056117419640002077149837,116929899861788086433583550897137439560554410560143,2069063688342320775158520930881954724596373,3451284593529715430532319360892362997951732364717262175074304710822551,939930807548256770668924282696241280352944745385708195,89161368779738143390864862889946891608519724649124,2069062358465069982508403573568771141290662,138853227292149543324428288735433454649030669650603,1192489662579709141687774720447346161633964,14005897079645253664139964477016235410660706989,5370496000037146598324610890416555187470542614521644468913,7626353389473667493688002308050179256574069508775674268347,116929899861788086433583492867369860407661152848573,75734508129308428839743450403553107762698265967786153724496598,957889739667768004063916577761612732796512313050811096,75733233093018429267745063633301463303464251129096121099373273,655578125004534496867907153079541529816902038469888730,116929899861788086433583492868255160003609599298268,76736662109366823428180589061975287973850507170249930538109661,7552703774137453263998177604554747009507758986916553837290,655578125004534496867907123381065122707371273055259372,3169355006294408417527798942445,17038961821339975789274985685293471414312913647,628645820816771334291326521703301445344216515389094106353328081657,309516149943092677814504186,2535569613129940259915714218747,20771277306640126424791585458703102,1393936823390761281105054805615532368153348,145567585764124651085870302836875479814,31141527136799070833415,31141527136803365800712,31141419010825595341577,31141527097216652233482,3423140369565207307,31140392088932131392268,36011359441886333520653,16771352878957608311576556180956321894326225679,16771352878957608311576556180956286701364202256,16771352878957608311576556180704085122231454482,17038961821339975789274985685671795773244590867,13738451531957443564327688902398171736215276308,13738451531957443564327688459622239983184268054,13738451531957443564327688902398140947741952792,36896911257011199232793,16771352878957608311576556180866247694165625627,16771352878957608311576556180956321885736291100,13738451531957443564327688902398171734067530526,17038961821339975789274985685671830966206614303,17038961821339975789274985685527680585168735009,14006060474339811042026118407221736409068817187,14006060474339811042026118407221754001254861605,14006060474339811042026117964337749053454240551,14006060474339811042026118407221754005013023528,17038961821339975789274985685581743571906480938,17038961821339975789274985685293478011382680363,205541889565299285780220716,287755486162934430027795245,17038961821339975789274985685581638014763682607,264785896022613034783492912,28042365865687722445617,16771352878957608311576556180577982133641825074,16771352878957608311576556180686099311024294708,379630897388925621103938358,255110504536542539393485623,309516150195402008818043704,130083414597766212697416708352711029512411322141497,130083414597766212697416708352711029512402732206906,124237408048442601024601949676671312092714712582971,124237408048442601024601949676671312092725450263356,130083414597766212697416708352268253545467476855613,3109936311410168766678024244031,114737647405791732056277961991960662858862888373056,139583175240417081665740682737023693241399242541890,114737647405791732056277961991960662863261740190531,374782205314667648484756292,80026626587467589949695697396519348037556636633927,413466503845205005954566984,264785896022613034783492937,372364058473490014717528906,302259497017224630209760075,2416714067189202597157637475148,137391101233953081548776640902458053471506380245838,116929899861789417203101948476641715170084911631191,80026626587467589949636208569769660496532231572312,85142239249840947962653422718637352676801358220121,3109933884407737360422433901403,2357307456398665103966175972188,137391547248857052161239471615347604880017152953182,655578125004534496867907044142027884579275158236056417,3070215826380479234160023030626,924967588766774467400530077031772346353492571473202019,3545741970973353268924210727780,19392152682966056951115399513918309,957889739667778905727811161920658818722671642480102247,655578125004534496867420345539697150294708067953953640,655578125004534496867420345520354337180874005453622122,9947324848207237630266627126422781147474709355,19797721619072315586065177366252396,2476085620607665420966687099757,17120037456276620554072535820356462,2535552680640950998165506444143,166170619570045081110675402947088567152,8337431320435439923966272570438311207718585054729453030257,18904463642770898426850956665146226,19391231570947150864254851308309363,125620402954761767886160056092097694581,9367268323897317313010325813229400431442389137146164169590,19311151821751001351771730061249399,5370496000037146598337907470591909476290831112750574226296,7552793603512104828486799865805776730366842942778975701882,6277757313511685374559898206484408309350316320882126900091,76736662109366822803737945433176363082695257725773851103480701,11419310158215705514875537217151295870408313726,4165733056651490878663095778141491240268152492675970464025699934948223,17038961821339975789274985685293407634317003649,17038961821340138236725959885188554385305521028,80026626587467589949636262977335329927358776757130,309517775184437295378811787,559515544592442358637622948296540615689822661303548668601696799632,875220383124369,884016476146578,892812569168787,58145434444992562613140,58735730255351268264853,59326026065709973916566,58736342854866250910615,59326638665224956562328,107115236249,107117267866,3951620676003615913322891594652,108191337373,108191533982,3991254102435333423181805800352,3832797777406804747994717899682,105505803171,864225266846629,57998473091917868845991,475121130313705348586359721,106041494442,106042018731,58293620997097221671852,4090301396164705704361229634478,4129915477421837873158001609648,4169529558678970041954773584818,285340733540735729954081715,255110503383570458594724789,36158681197299221744567,37044124912837280222137,31141166809250223705019,80026626587467589949695697398880819509367610952637,80026626587467589949695693769741492846108867447744,80026626587467589949695693769741492863701053492163,117295275271120812163134489029392487159344229403591,80026626587467589949695697398437989620183106210761,2089789081834979869084947008459,655578125004534496867176401969285815156055880856456142,1128499594803228287123341851091665493220236940347853777,939930807548245869005029223115019403135727190980578260,10200945898128360775730025719865518119717798211603372329943,80026626587467589949695697395190786138685978856410,158860514947273399491817967976935476187,75531801882123095326535269326338922152321541075903107822406622,43995103232304304933567792479828289932632498966474894324157408,511803345131670107233613654891375116179070049487137817551453440995,20764645405786390204266195679047514096451911344200333386263777806904954005664767232999,309522054775019198855531496,80026626587477559646808351047840059572507460389868,309521021667257088340675566,3545741969645007531853166627823,255111389692159642696109040,80026626587467589949695697396518933690996950453239,80026626587477559646808352261931562013927949618175]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 953352433655981541867327446623646721429832713608006976594099400051956215289554764310816935988769289997426188758951109367773010977791659677456766486457216209856785928126114655360650336892366656718887118974406976445384667889957827159423156650151847759259108095697548962090727945386396037784056972167901267926609159745065812037287369903128981077576376446784298822597030724479861901151892806747529078498480017366460769178564143224427589184023066100098047003336869434276583749234330947600859787399938442940954281823160720860207228377747246908751107623577127409468619949197942788751376173654900343670988287154854871603330984874057783587912815730859610888982124145404376560710516738808801278932690246454526121431360995291800516085645491865947664523455348708328662749831818644243609707803528464282518024745181940182571556921226033076273576404923510095307544540253521704264984014930285789480011033392831825703039559257754028103720726346489012646509003095416303329989538269340378788506126327757674751746632000666024945066333102694210391765709263513657039406540504049386525521284771902088858379949388966840057086049725626316294242133652266655699050142153193211639467166604170390814290137060664205378145794937909712030909256451336711144139605860047243701577538082798452557236778712618724030085710302349486188346735603569696654620089879643266400771005381266861522809361859055368433274949527061361244935676458386941222500612640804889839295614695197046415670294188089132369410147288260690063492106207596318918382364815311363170381779803877668915253237467850243732459240960065003642226453458853341635907401683506363369531479441017921682895725139600440405732848719770231331338495279346727775491697919075299457950072448699133638657615748044818345226533186017832920227207249708510953091006930296795284539777089123131525272628324103064769745887019896158953176575633762887819915489114480746356214711243531789466799938986302948445584468033591444468291779395946994976205551467022460438642217721320484469073056395844097123499847779577752600111558975315782365057032906066080153892437335692624301193656952293251568013369725896811298626672837000130995304559035286706044262542532198193107534111673101133463897152396827362662271298311269968065137498354557364980083330037151310671378398225528812539251289818560319817121031202323923127719452452119888802458594105381838025608997724228446349225495341149209281129976573662285763650944204427029087536700191852410040037084646306595040454562088176289332571700652989494821324358584406886169178524374013489030227404471675197723151666032663766911545095536066706608382952664333177334621383567137288091751255175167574932884306487153148590755928542613927671253830504341639264564124010533101895708990104589389790215653756159394025132284035969429697185084175320501572963385811447378083403300668368492075425991573715867334345892975418318939565898989888754052233574436182075127811716245196046013274742353040278994484091917840112956028303893784717562655646721866242781834430807163964705242674857468220647342825610815140736824348858632435887034909770195812043904769779216089707331782352179532599610400050777214413157038125031994365396082214436858230380378160067056800985770634550538173149532252150349820628951497002658752344467411931436733902967442256563156227513174502993210079824786247089828314993927504307367235600924863371755472095722812871742303896206929023692749060382139657713836769992325004137863076168485552190946976408218596052632633768891584254034124322018369713912972450496627427576174744126503905425188464839872018500998842757143993366430297887139588453157177372646856722522853891699864126049306904385853062516774932515230537381392621413648355684652783901885080)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [9342748395243463015049351384651413650840448266735945927684,1140472216216243043829266526447919563774988085405568007,9342748395243507719989578675716291554334609298114051198022,891368817851641871514445892681,5370496000037146598341893450817208372192809030908283604059,17083563311737037035558047528847227892838321244,41966851006972769236214843652677074639108894903232129295681826826723282058,2069062358465069982508403573526991846919380,343781951487067017196418828386507400388295148541541925296810462751682114505950,76535794853834449019284286541198408851296533003910952136887546,16815954369354669557859628502945312158184787235,138852424421751630206638840321107985365563639483686,9342748395243463015049351384423633892390183958194005364060,80026626587467589949695687720389866175904221121886,137390922784420727288435155488391702332713298972041,62276402008639385282079517879546467425378671066168152206232977,17120235558119995561702483995643308,145567585764142785859454947528117472697,655578125004534496867907153072283104868709010575871453,17769480684097247446996843221634526,80026626587476895032810459800452740762092935466481,360407885679078772385037358910126299719468304009445068949366394367]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 40087085703417247128166142346802792740080111459517488036071492110714986232508245606121093318255682442211133146407210487733053154073441405130876350750323191982098351173647394957940963233382637390641870578121294827721313708419311246881354045610738081848370833001713874851087590955216650789845123318500979493050923454998265176348211321130396652374368914659585417731405925767372046947892725769507728714851841955145146106417006612960174791207457878280013130099073563069522539221191371026984831755668090740170685236455920890108922725848951328956247540962283617290310355488594900067440305375320559474864737219914310323390253219180167702175754541795748820742002503524895205171518839955352151596872047152229543270145523850298911542873424755939567910730635891606906818040748524299056067938662015392741500964788003986190368968900244522152515682555107386840320784105831305234150844675221005353628494118407921338666922445830340295705306932900858141892199613031041320839366907962648651832913755805246592077694221942713665121458070483759168650195788815755739933635228114141856681200778939754192112553733093118558608852897007322697835472790475917828383463223696901511242654794767100388937840163894408395015516316895157376743776962362533694640266620574778410011476564353041217049923151953960865580330598351148995590696603193328054364592337471219944833616571079853630510283206598028774951576484417830252070353832307985547638889763027546359669898288577558809769054678923784623960141160961384154380883933213897249349627015175828202679492003097761869421217311662057501540765908634981682044358118592919216648445068887394704563861330958864071861334120785903648151943947125599889151279178040113914492850428715525897881557340830079103286216233932098189518397325355457700554992210339673427417147938706530283032265347803528319278910151630115569897733110332096856847342500195881820256436266713526151333216812985450057274007743544135620394704481059358134736031618722856013712615712187061796718510043250774059809569427474583594748810182795472799265826138714597397890272761253870679750495604253328189368922578513051679125734792314670530427787323018138647500811721884349176628978612930010718098731457592819677402153694624268843883575096787788647299766873429650521113291548800477425417893064137389445384200411443245356041971456386341942500268850768001105144643912568849112633483591200385274710350105357821910701423557600299813879421562405184316518021097918572800968119268419836771754034957595308464873768197590732166620323822515050305417733525416463742507268215870925319063578229848140597470504754582460877688226374262075213702197195787310762961777943511648957407605840492172081094365804444534974323188486677965414370602945827071934886630233510905462425391582509155364635256311522455605255695820306286792596474256127036820723186424732805366442451558566515602805985619866569616358)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2069062358465069982508403573535777202523732,145567585764124651086050413818904727252,138852424421751631342513243977890541389234821811933,145567585764124651086050413828031532886,145567585764124651086050466613448036208,2079951394206540013339231651036800708661145,145567585764124651086050413826689355717,253235702677710571035622272621811224552,1548322419222234271873604634996689566043084018148338545143368229180606325674722328691226857471]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1785339504658265291696007735071215728039556969055885651490729352985066149591489475066501834483422439501996225737226051246150800524988700548602414252349381398196285255698749885611554908312775111889662368771600739570176235817384099806576640182162041431075904802974544937071897631299444213831960711431389339552145409925753036855924450715476668680690421095444856939162696566966341882319988418922352373234464764205302664887855287623090079099098842495076955539086281244716080441935798588519877031333279114199742336798870201834905789429764857681102635604649485298725937310935378099601618379038726365723738145157978016262015331310854008288851107568283018577491347984269027759318605232014348479477641288226154559600796208973857544877568909895749193918811389520202045580347057124439254742220975417070651440334806692739014204162597314260660021402849751417578870215550993143108474507755365927954767404734991030542238281159145965813052552762566095726451420049534035886777006479254379519055890658664744323229492549242291105279627960918821936953060229631613052561629812175510419711401796953434567192837274789288739880663357334164105547669981426678270846032316235658778646816133802464145836593521116652740843879102935475177918849435625059558814161607361309631689313797265684190478905710153034615202291820680802095156144925439872689851314050200988796746663715248217766258024476203520840015130711267384488325456621296368033071574472582651538369507220019842320230425782750550746969071997622240326430334301344464286510180921445198699525971605228081705975285085673302190611267109919719584172939307106267118292573411033450257584709603079452566616173759434648812844092650144879810220359481906791830124866488683925051428427544061037221119338407291962259682053048950146826517551392205728786088142688503985686563623517001122732100122151598177158701575482411290307429550989934994686073315814760130633879683428067697134142000688255962493166230975880558274881398657357537805694088194367181220546841830562656122601290452573163356907627356883041535856148197265013923382359998528702036218348182026815236548025560424772470514366450609242043682882583846617492167465075147516063148906928433256493983336969314073495512584555014485652664498867629854233368121443534998601768607212640529982475953717136430994302300045392723871979558365880218832187922250172082859645937532826650395241456356517683571519617158170958856866195720209703734753931756967980959848132732951967445288368283640613596119705340921301199649274744202728845201044686251694099023059842123580433955012063491985799975262937831114476790510821000454821967285634348400366754343810946657918879605320676427053595005336449110915450446102466204380078573744339778704749372911068168189388119285540970263813004081854313469816880385028399606210220129043595302927024021063507766417109840)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [17769480684097247447027638405582870,64285221683535046251837372896449915130806793990164711692193824,63079871030768880419850498923445200969957093753769792352702583,145567585764142785859454881548561436924,137390922784420727288435148234394170972525183258988,145567585764124651085942327436974641582,2535556310961031501890886193613,492049486349536278962819535,1192489662579709141692497177015405178147289,421293161777464051194984022503537648693366807178979736740856484351]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1271734030659502344730219526588602722324278507289221857946381647813232449272233643027515546292968722823204495750225184009529947196006041821567099873262993118144667202657241870649848439514110907275443388678613523541078831667532396872386019893435567773970378965816653174737552726351978901786329482484069927054775934978496961014724893275794170320550381306917751731899946325627300057998034268284845502284173021897361185898341980162724981909577511509291064365249711401064838968301319088801615776870763776300378679372839568575554932252951479434564604574922229886432762911069666224781855139764976364730786748942033870742773164438874269176418999633682929037759856258656581495223438033322815797928212895629073036047337452765342136686529027434458310646513464266190616264886685813494055301355393694827186879619476704597183541669430558260285316724170600705001474148321015405834448112985785021362646111830455379832019587842335877081900310668827232141536444041796501749659671286679573122270282035376998415773278118432342680484515943380067433069589641787298276627399696393015132524011396337339218193776907623769595455540584607704997734481292136680729387460954446515806332651054118396990940300455571176410287440246691500656406921052811431396903754769340421893043231313975833419325828654580080763856752296437024340123841420352199003355807624825817063365902973251172461897459601283356996779284678886939387215038591488357566562539786137120849760361375649744154184852618746976022001299969903466681036081016629639231428415059170774971862923972965351029206269387391090409726508551900566680345330022723141465691087208259011632157214046431944162750338962575110044557209291346268978748448735044732306457050312722689744646453751902712541064166348507775187543935948661189202564226126448792364930016842242816375795907164354911529486733624813363605051238638777962326331843815172349531765434620895233317207881170515124587514967467871302219841678083307375544503884734402789664581480874479962149088719640283055752022372667387980885550216865097446641518374479422469309656562999430032438991590796931890466484930469486083830712000525756622918807637382767366072814889836638938481849767628728864377167586447166037136553232116497397426798271703367243327060026423847072143577492672644706439454074679773734953004333428528432171847455523170495712955512959991451584770150569468831139385171087026033853425922709224662489351080392136769707954434545203017860386510073722299135562801339868894072930369633266037060775687302445620486826885886332665311956992824126373448350059997467168294388041307004609235796408272239682255033084849131515538595703860085631642642132054992323337605984985135165955597401845637372567063418029371794864150415730095386996241851029053749814474390481053900179554850358341547111445434651798330615114286459885031057917896909077849)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [17769480684097247446961658849546759,1140472216216243043829266466997778293173516965772153369,75732325831704953881513293531407928302701427575171507846795810,18778419946825364394314770825116266499190706875,7700179569185654348126281606865869259027965546109107851967,10225732220532639186700837507609578793631647619467684238016,145567585764124651085942327435632464721,655578125004534496862876531136938586095028531622728549,655578125004534496862876531136938586058999734603764584,9768875315852977288744936578962272050163372992,3070196483124697587720091849665,5122906617062105619655132281820931963106366076025630009949644571694020,28272505497853631943339164265891812204950365663283172838707185758543696895]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1130582529212606345510877731473745484054562658836862509758952441376570475972115145680026307892876165632240588969950780314791015559958634371715243190708828305716097875770306750038896094244755140268222652165803232231276293645598925196728451389600393489057736178041506399090682151991195483089772827653307937325298540918515382467884895398508980621386529412812924096683161413178595211542159585074175739174549650055104839945215905628194117668345157081149873455321640322987989671853456394186503394683064489835199583165341858307282672409167281755627383921542217032607553789002600626894000847722194069863203399566190325094506560749886348862744248208916813762624118705536085716908823953984725531313273656228554218472069839341438255891824681594198270697210697171559121091978488336217779798043212335817993677482169203430494830021827885786240967319679818938105524533100467706254520332805014779069474159082437852439652587511227158183776178121882176152543355439634297364975727569041995047811587214845125641924624171521248091659772846499106625060097839390527484918789209412588132622165144920088820562429138329319531957837223086096548050771344787127647229991066254026527132908895939281671764784585093319274515402041161515408046535179691954655171614546195239940139507449041764179129783351686906428381278043655243516474041586651316869332572924317350797632200097387214773034206618740811889926341138416395635347595585692219536393676314268772476502346926716665847842659031756638657882582180156518407687626098501437763774262102595840664164886114381366247932017323853160727457011165263911470357440351696093888397268194878647185960553933208784289378787211480046167050900825155607043171460279909562614902355377348045574962655761908766367957355460179090390941092243616029007599480094224889549998374083835168505741745965867075917242410327521877841735253741480529169881209891635814411203147450435432475629878451925206493454551961443948831432564339090996655258005529410390884660154864107597071128273860720844401197353754299651672848219340907914460256755845892821117706354095055940550874860155434143373472022249269751393633529007858245750546525594015990934123953660555767998268892003076874852245172745021331944356430830691578563955641354458110989596015674624512820355343985348958987224079038426442286548744203846797188734639906650117427245866939770474088027648866293156961361721255546410851445099534586252229253507386841044881995799808067606535214677986051308738476005793180742946475920138509422028097057806205404749499118591564420246021350431056841671670318084975137345933527497333925480902186152814608607086075133589038613609659691400696255835816632734248785318881932347166913046728761481420288224538101885222877758318750998964908356651854297190026944040852832350028861005192621259755429176810983318661689828281217884)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1192489662579709141692497140986605474829319,2357250630834178825629524251656,5068996583900060775970526431391610723033923259505151479820985415128197,9768875315854194292823280759942556855632286929,9768875315852977288744936578962294040395928844,4826232000527054129829101970214912025147790656510708854134273538413878,34156786144698122583704509561263415,506242194763627036706013689331957837219164209735171348767534017114704221471259351486047679490855697012223]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 17187053432638196333884722380915372218610964841446564664871874309638816458415357397926503199585022591544889977856517320161081819349940825553786605718364490883456163410869769261551264152404189694464578782821077559703033342562195562807473482728037061202730209728562904097543262855627188045906457252764921283720234503510897623642456473871774993645899634841482981910060601124199201767156476545967919270471380580310543770091139486165493686709611271818228885022192668663236824866280375184595657225199689358707007821509967740035949306736126542556687100740547745877895349804630392883174932604693572177019422295211333389895228219418289239068125257839442776794586611069278102629551599687375683913065402857432347848733372876479103047952802747396182505114947991478607126743966848746736250838233764090996683141955414628875608320813761395117362322623280491938318946289809736797884102014261353246175345192797237337459858437264638946174660276028502037418801636358906853156782360694105020070191325058231223628605397510603210785352443138547559661603519520620411368728871729375845757063387803451299009174597504654570972516949932311561384108531420730369948609601614316951315166038209546937191260831337925537409698138821154400406173360543777753887941260496264212502451463483837672998289773451539852042965089714716808404983265742078430198253941179653683106998080478753279912127514567761947876946238402964889794905470367480402306154209146211519559759713598453855052768843726072407202048223816459942717040818742417430353272936815717391595557727604529183797763443385668314379524426357454879951409242180978810201291996579196875984461845888504411917029835033791101079117745829791334538392547268256726148006908901215577655649973088412817688366485924001599193780914794899721289990351449532612559169620799261607841036085323619646469025977011447405767104153020156992611120996216848257850372988107335446351585830378236450136974314086030152507536413136004975526838057663973372223325578070327444722857642778650006577627784579892856997245172711745857105864389333168612155979485837582639819635448982606354840537018495260083816434966764578284388257348499197879515294203747821576492130038485565647010221056203993175761984329224418592648342714709170384623158366044727017871610218131513582750845097977594583000299167963218957349292644393289970675356139080337599367602883707976841243387486801399120889505366276705205882000415468732483820136258806758572249795797419445234681520435479999247669415121394849200073273383992899950560288865765642308378458151958892865082122381985004311828492581296568672805079699307618793149071068844670761413602918420347983813839054883420862729542267704519135017126643734437677077424182121328943843017163358242194780449371727983322391438303659361963792)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [255110503815966599014733370,255110503816001783386822210,17769480684097247446961657507370896,80026626587467589949636236375358785643366725867412,145567585764124651085942327436437772245,145567585764124651085509904904517212159]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 953104930109051499359252589485150737238152592635433350153554915567294468750770108895462321380927526247096319118121341714240961941721746278482625712241459165086455319265246800123863672011188998377984189851661185542126491987601005335679910837761247373895829523722055581793060440050154423090604431735385048430149543439746859042978986471774070612025585134060355858855222819276929112132850593432641468932957292000786382392483990922219876671968615586370079550330677029482783239989646405624779020493797714920932623926305650599320253240944023259176915422748667096141460397016992211738072982546645440706006837059042767235227212871393479782993749188435141301373549175967485685409158651113032035315593633120376473610226855709663852532272144408126009074643497965122386216728626586170541238827175778253224156302864408471910511069010511566169769844578736448339013759215156359498472678490638761075535682900828733596093579162088711679503247943471924180333021589261948392898939109942517468401763992454800221117644788802218490372047915089577823410857492893961408766066113000813305447097374303996284577789666518238356395363573867952740841471876303527571130226156742404509259476108312712368836049736588648726678530781132995835032681256931578893327317106319049394513716999499043639983546044113500769537936904088820991029740903188107936276155494547768598972599777076704415158385656566832554373933604586582307123995835773291975395513477403578151967007817661962570411537498847313331295851941085166981470138680734110465011911005843819510583218717216179916010766293990959368798378482813332489914852358425310041491599324935521279719438955990031353428533298183400786155955810846041979952948143264003453346804073791308330779205771784101042251167363830956504597492243673412882832811458657864419187114574104901052826677198636898809486367427424268039813002782799406548079287178146973137624578469297882047084377440557047244287647465298676895709569539443984768811195528946516894852338441689844063845070753489124720032327893230410505448519029385485931178075225050881588286557010374187552166426508080209497053061227933359072671130378697219671666136419327519161842005116394957884169707700927242255478903816792469606380013116500253078213655061167326129803496959632503282259353712603470353715648620704245540266411022920003933475191696749506017765879499383823665907283458646882093749756996016767709330954040825279815748862673967468533681200823102597980181740175087634890718563845616152626185707547838104075317206815226395051374873503297182066326355300191458890822861767267868261600139715605945402444209819150060982920332631851910326367474571830204560610082648194338114931061191820250633360871982917982013843813645427897342963314688921960581963910369240472166965181269677638803512899390987882690311564)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2169126060070464776240435714220,9342748395243463015049351384661341350113899504688924874927,1393942142493937997487859408486549594986673,2270509519682265552878721341168386243975348,11419174031310258757607984533282301521404254397,9768875315852977288781213061386814388106582206,2089872509375343997605786376387,9342748395243463015049351384631604192360242953079478966476,7871552676012209711025338238597017936586362630425809934545,139583175240417081665740682737023513104011217492205,9342748395243463015049351384661318380523272781337369401775,18421608023648874424050200218576029370987469232,360407885679081765540390432926890057958685735593336192386122799615]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 49025848427163769812959036663897153430871044037951718399178969513548606790091330421500606873256082615212525564921257937417685598649265834661495062475699704398370334312774815838473064781304815064364968677544175001009778584463561918004725344786623403581712009459376724219630234655078933347540346320727504457108324674162119436956230517546306925277546251551894381053934655595869631302158879245661856853586467799494055793583753243855036417328493015582427916164888177961977969737985647241633413812344810343611340737733073602977644436330184758202733708260989744667153772908933857593512529540941847014170555120047413152217461484791496476472932073592429294181447470074970294832767451420836724373230667845811526597108511312792224208248127197260309118812058924911943239871155005422817386720262147690912256578691676086847596446165035997974646155638791114446995143978927403268328897680158774965651790961568370515767932245730103527617693147420019188088808213936827076414038414288094249147562886597471710193002745703558009036273572517653197434968397506111092485570805188148635159636701746124880574982762546168775339731179525576512472880560916191729150251240856621519874664804907982039653512891693207608104394651669691042257194868500008725235607823377184890879776864963798253221986749359404999070514540038148280023506277234446776053646205459214104484791699880202974019148911383635042997864932489520376614148679176896261060737103890174806644546842809853411164436730439979986434268336589743980381604901721821223701950634123801918579912468976663610814137718433645244540348227463136962817435959794350138266339955757967456030996090096804837643051955412312861390575861386263446406453383709262888275990215194531685903699791475065601930800706342365961348482383239371530126593677762861106617600026553576566586545565812650588670861965734639817196937170646515799067552894777120158326512989624510724946417298480035414641741761708878376843310091153905699456033251251882598052802911592488274784410081605633209708785351782500017456122776135899758323910685914744306723790093202703550440260191942807129037677076660639216428019593421272530094893248994385429340942975931658044092034042735960401124965385142554880104205616408055911201436372394194706199012036064853897119215973644486409274445369458842214725097915520735876889375124182951635857753921640240579120749291435085495195235007065507084231890907821975158851577751966971111923101295604733518459129379842691160073215038496252162882734836929118274943252670364096546944777303383560508193001867276757487640902396495532248188155469021887973266055434675875216871782408495792557496285105069092927834641501099637210890058762604935299808416614736614777823757789130217674376713824457233472080056487254065961657614248036113891372293460868640940397044411264729938740805101551926688246968143513642047525495827966)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3951620676298763822900827871785,7699913175435230235116444247372883684154254822819809352240,2089865247408422700479169911456,2089865247408134470103018724001,628626735999933012408131844542015179900536738083824463769938844328,1140472216216243043829266526444288063859582736740014777,14006060474339811042026118407221747406064212667,76736662109366823428180589061975248295689687569939714313968319,14006060474339811042026118407221712219812780737,145567585764124651086050466601368443586,2297889961289993360087553628878,76736662109366822803727044432435809758522002967960445271300819,255110504194356928643554005,170158952941154540708967212950018218711,145567585764124651085942235074776685378,42078114560416586896617264604788965308068961925982384948943107815969151882,11419266593432514907128024103679641473856199563,1192489662579709141696039600395902948105187,166835882951691039296874800497369701348,27156561822587928075240,116929899861789417203101948476641913376847027559402,1361275035269696264840718257890508139289582,1125517766444595627642276117139511252496021605374123003,75532218717914131555145098128424566390953014919735232573627391]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2613404376578769938291277291216339122222274960466903231973106520204362399236994183595593301085103453525764230480803686948988284080611386856579091877319192216688426038592394912171136847025348786624533900736901496118201375248294883903073569573296204947375092065267441246895418848609856812882602337885731430204532122977566963961651304315056079504710919273033976470508369225127537156481940799111952238417728620479609823522623848977212824772742161051108902520213129723055544944598271524814222231393888746364003265272782577920320239697057773488600478033437650749112991247085503485428992508367468606449758380645340020266322142653032289150459984010945432142148590425339042099549912876412389074714341720159609061964134839081952203489062944239818171735493711828471395568446491495581343917027585019350237088128980020765720637829705931940800737135304800120479244088435380983487950367315653820103535382367748377106640063111229291818437690387684631926676612265203453965655138383429563641146762168626604891728998929364835667739536249795503519532535037379797859636208511938545735602931816275348595516637298930608820629787707537303669792515842809920583390474824633574279627308936069610525073000551857713452015400765129011310401822159195291166432153626567420687865123724663584147648425380794090954588790013878348150068510193268218983260685998237901215276348789600936402762137692416896217459869875506214663973574492601483996600655128233193813105766552479045432001780118761367589766300419882145619991968730359627078639497907563379286077358779844559312667311578415902278952432548830456062732890154609407741291554766483887908841885210056433714493184061451360215673734387778559937391119783089121700910114795615616237067632403606717864870066955652622509670289386144003364733102034131093631245688335009601183863327872884211413023335498671846243168783376267679580515650372050378541103475123247999163212743007500152556114106698944493591576570612418234105669243806761425469619333249463162998290135696566675789584186756140117764641507170004615497592503298537283620144248992196515847275882874050552535115958735661390829904627891811409646568955588108432573052808234632228403604201484874360581675714528848224724268297686039114597407801796396674548533110223279572184642601539575250918378940269279174449690321993468335100138260752979466057452481796241069300641230513583526036506590364190648879796108527092176806793175808512713853602082503443353652347661042418706959714409396832859584315703470332590094567063554994560934484656887967524539574567192706778617140992822638076637537917049891977578806070366504690819480783010465387674239293079351211402261867251931924760665740537615069158943241400636001502570948799777212725457381544477355748032500121858897085079531727711071984191606473337905685924390334149991660997722454825692919354906661329983229094519153067804781296150885431433527089448582712735622331225601605140461129768)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [17769480684097247447014432186457116,921134988644287470510956698656,84570485075129400396994093016924303542704889646168543020866726,691155909178138842010020673479195066997349599092295425426342173871,1192489662579709141696777686320636717063434,120899813877867913964772619,137756298193753453017986069439916225947911939054878,170158303695995914638586791572744822048,1192489662579709141696039816658846894415247,9768875315852977288749771839464847198517091730,1125519958697051623996653422672806284382454882958728598,360407885679078772385037179235053497692954828915247196267701231009,80026626587467589949646159243799493326812849528243,1192489662579709141696039816579682057215445,42186426132983408538807632449617710298324302965234227551727662794759986646,76535794853834449019284286542902487788361807743788749471768041,1125506439449974597946860793760905415967542691792575997,604411940929981737348008246815544289451519]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 29450866716659169430901289979603423411915780148810300344016477963348319890100525820870072518112895769352422028683152364894757846715799259457629289496713136117100624894897657202391195047472852047435323129423940646246524524604879419750300703997245623656993050777306740018238255593720129856435336512876815415111389384256680676164380437194817026316521991222547248322826596612598363179056237669408029669825578911002364145460835553635083728858627101086534155303228417556196571821315849277496932706188413986709090917808326756072411022288047262774263827960400594459635695089329566959113239015342625504739794589654891712092335005091055334132210264219817820701832882433319798137027948326661826758483224130647669286317130657780165767762081743697831760136844229377993982093691712987381808097900871373891661600706351602190297986891677027872857512512664403283159193046864705346486641135221375918961616587694936319139156757915752493582389721212992120001907795976816081338532264046423629702614611716555716826747961565501909524913631216949025044218512825875009539762472491640422362914075424804787836379525956329572271773072043177026743646094055162880203766423406244345807266099252578141044153945188966225831978857928249642087618607008202849246272065139098017122965756832826600840110491291024408360358694029066011031291679424100378207076364757157760530646184442994286669301701397228282062641010239201003594021130027699735952416184704357015682169025886213109214862900546278912699117173911049659062690179045814129385102499943079704066618508129486231891156767071826090216338689452020452319625833000516232031118118825041586802712078673456330809929058927603557237842556821755115273879582368695295538993315306178499729272247470172940584826073625262294320470060719829966821104105415503515039573684882029856568453947794182759355094937440687753760968661843950844764685040142964063807341024111109118100618334295798004910902492334648721968169378107752172064698144726836910897806942342277033579510758438031049580808811479300896236650658889878442700385415894844096853313382145598101151831886303114022078489106461017370612263770437004830697475675075278817789729206137338208527852436575113595751062546368687955996384817389673279738030992136636309079498502417057586990171179274073923885287932073893183554417258268404519179591884540175751494655449839650808274573559987578894660027136026905870268247672843499061117742301823368788345190759326625609011762735355195728926620728238146060225367916949333877732877481530701287289703614574972968561794692869112915777819359307556536978600649432413443928391147099313145292339694760904807148963185013114152962290578813223680428279257836082766599209219811735786713017918945249280394435718811309161175617352100866617455084044180826537916514198334095812828426308380742071290182962762777201857687826332734304698938428976698357336419047064146258770258)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2085407875778492100731746142495167210217428,17769480684097247447014448292585461,17769480684097247447014435407683575,691188249002504839780321898215368896622187276611191636796493422588,76535794853834449019284286543145866800085313451788521937199103]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 7893022517838504862785621482844272982764543813394194715103030240337832287927454357067307507891262189079395595498870031720158686282645309055496446518853112462454013833251192267814309172142614975972102158953900460263216508399908109288233307192358669695508167876619264332024253033496919004518281719455339114945795421797213093521359976686251236457642285239924141217069627905698654642475149194261359881896128943280040902708853736929362115358912431250984560593448329256517344787348887712991570263989399927832317485119167005946820517632886053976843714491460170737588507747587024139848449243372834095005044104847449973793539631521654974601133819613462300108593363726692500340443156639286463072021018497965601783338855648736320459168627002471015738027372568497848454189568822688352232562631421978810556727200829298400328036346470848774775363427828306961025984246501094799038254597311420755750042531197239644661903969921888388529030819773390563302386505838778478906406919760690422831020756276639818243150949410283306848926628754986131509767850282648883493985801314593380396344932443906907639462925027785731538438476542057989627341660700838907195497083819103795125047386082258696914416088574220111955631343942229062832635327810418602987837911986045841166388333428458755811544874421206649332741154653449967334659100425426732238368355771021885094816227307207220466494205723283696787947889128433469118085889374362442033019958665608206890665108553607317877444929090973691667877425899387290433237860276702006481561369136212147248358897447612844342002087574339920942082832201570693384713822904114120844353059033006296702277809787347406993420649745355440026973564879609822623782900160289593749758714298192918006566523928407279498438120717288979428749460870330909433800345327981087696855174958630012563337685450061607394405176976994018551058820694650070681747946250762832130235884583403054716153640905587830580597284370070253369450298917214382061359434035700589625348448624267038891062404964757826235414668328305520123262527902687891212429110808475311746879824281652168697220982427927649286388050866944625702865643800452950687001638671982228841656678520262163048865287485674912263026374591630724211742927931567633475074113733973190961802580711047995352789698585657460544823409674080167122027266498238978608371973194018109293077867497249141309204895048855833726215004632004572324979832124942014924536229261236578309838907559765499906171133450168450851437965822143651365938105994597339843364401986196094054301929405313465995671785799771635668333740215789271170004802217797806925779584255870194264996344559278156291074115089597526824184741759971686097552094327892597533217832750782621459669388518346222455507732092791698913025898096597886198829212581332657842232401159742654795322514081572576105192309958241664651251362181)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [655578125004534496867907123381065122761414468583710762,170158952941154540708967212950018220113,2169126060070464776246878167270,139217799831084355936189761520874656262528298803486,1192489662579709141692939898866577137623328,1393942142493928070997068298345757203652902,34678552798417086496277252855205652575735275399100760395753269198448058674,51428000973371297828889174475286276369424626450575643974197625,5983557083609011546387520694572173099925353208370625929641,268409573888082134455542186,10323545541397631884398692751662792972316266093028368605634,1192489662579709141692939754749187622592964,76740609880747319110559599597685036829488975289022534487269837,1192489662579709141692939754749187354157551,11419266602073226897908393224007598219413086707,26947370199269843696151691505620818780975862024875066513552356675901350397,9768875315852977288781211880560907533757080063]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 53439522518766067061959395959373472140382419950066370565816900751030889542393832840238967719373984061550143141877390053279382085178736333714328539868850502174610652924018925458921435089960319980025227765655866696009097507354137866713114462393074173231306916536086876769438890186247880989589334223385313334409943570916614435421554348723681886014462655715023581992028310718716979875455753316560449446140212524355555205841673959880537997953832265164934686760447801466001675666754646077719426467892601502578064193791644127804760722738542106967429762287428945076909429809154111330155139810310636500984307189694805587782666751385208740754520007174883406572337934864676039540279266832717178150907749355598029886360848319298926679799261918353449978259469842243497084472553785901732383566377445756903131810702571862274797857234973816653078436909408975837182761717023233437323767545738393816239686326498870521890380146428111894898094737982758120780795096246202693695252294010066004936282536381200645285586609251889689391432599456424766105443783157753577879492774754894710433113910884692791937644561160571591808435868903892834260259636701803938616897888618651544290884734138402460074764259441759615820719037403225099170987193234070497591791940095369775638349759344782978507657724936691715671354739442518492729026955527036486657795611592769959509580966662259591166195695521546524660934302421644541891685523371180844303174936971204025651249110044014740351591922194589644297282292946597082898947589355217780028609682842017891513514857033540842050728372877861078118876310172792398158293978855477087475149629008535713964034708367986075424721955059862151940245224630075342192247910689625490769460200278693516544073401552963757306061133237006830515068244070221369598692483731115472069997405075582522864394734660896324594725376952290733041439349748888917920023614604253748360461008876556466892259484711987900315927854153071315109504580413497965187090090412228451808729098592561067390592201010081597395638720018475319697282391027461415712201341037204967626376291373209528810088194202161523711873763704437239146940925555381611014963208208387988827492784945016351470649542394496191134687883899285348911480525181389453721447708131964176070335487796453064238769523726454604158988397219473980010741225960789084189585505175487113064096486139575741991684035625063096551396401020060810367388126147272996872515864808425899810534417506198182524964710797069828034627927421098371660294995950715968551437414842544134337114001125622470828224348106322408676304773017121331705638573569064808257908381736186645457567891722200811331579935468307672409958283739952427596057435650499801879751945817573936781498576787358736649771251248811828197724778886201908874380416906549442570693068625175731136794895943140290279635073949058244359572864139970448424094930472)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [145567585764124651085563934905906127435,145567585764124651084771299169781310205,4169637153667247622693760623358,145567585764124651084915416559564776191,1393951447820025694639940287568012966388480,10323545541397631884398693076359666822554455404276632937326,145567585764124651086050323665662141381,20771544752477665337808375726760914,9768875315852977288763070466202470286783046649,344697069173247405026969287317779679743598929379502064411071606920201215304703]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1664971948666875989406666440331139482406703863983338432838923482058924873496163955543134167751514593508786229206151522471149916090835391418024196567399233924990203563014212668172366545235792150567728668520198360786469982251764268341713435119488555828676358405745247169598966308585212631498166447630502290835411232480711933409883837455439872139247057375906393791556173583318450183259451443939135415789445942159735757801891738726884197871713208600400520790710449481315242092974009983900844881542757813476423790969349278436718828628493377604256835740729574486925876955350502886019946082002357401294838275063198664299992046476337821736871672456861358889956126459439346787341316796575855077667642738152605211613981445966534469963150375217623897102014059620535098794515811289449683403744300662700492649441281328284246071796678362403285983216870644683493781118429726016136667760116021770901098308192173275614621181077716659194756819172334896241774458495483061992541618609829447351668544509945087914910980332803793770241495917431026110122704785994711362614318306336722362247200822937020010485016208587696903615613471950322977127214093052036700184745899467889151174615395775050227173377519187607047336151495567160311339337683443906687589028209471230770325385454024763059515861636048371065076877821400123360601732938031865522767462693825272148925774104678457160445655581054798159337922184905524534207941128131139586180848273550824719510699920862962799174170850956942806122497704862443702310980416760828413023289378743236240699162082742735044513213327030838088114746253565484327333355381782563052489379941108782335659951523471779345270200771849432153303676501062285214278915848433027708700266912643095830149843292043637148400525677647862825124427933180709579360022256473894086968211779863513731878029559011371665119004567736654597529694469033594271185572548315017853715181211554281237153404049029669840034521326168044579232550807123575940863581221302793844576058652212844806796412591522355270798510472159407731533134153608984360135269143340910204432648598626872729902615550162428889700709637096177414781733167035251924026671920525562650292453114296778623231196734895478028141009782739420387347387648549832607342872810384198631277612063849088972159322891473150095678592467560720438796814257068963610814242476657017544635793848326294748315546737224146227976770057069236558322102493868401697431255038455398048121759637616614762886610918432226705258397498927589757602932481470290108909271139348002778764642540128739688037541882057664718589036628813760457413801119048224670781402993369060462309162579793131924572719585664306157531299276437795169460422180448703734173485846197054984041365554306889089021611097763636451433309478501746301379176779646039227940556959802440800409486106681009047604314440773559013488329727757436422293493)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [145567585764124651086032313658488284242,17769480684097247446871496480154731,80026626587467589949695693771954994061762733433989,1192489662579709141694711434811598596629652,1192489662579709141696925368487163483546911,43995103232304304933616805106556434199149624041811953339753789,360407885679036866016188889222948738470448072480862209679551259966,76736980892392604841105412961362419599195073562500612360136002,80026626587467589949695693765019072337640174806339,145567585764124651086032326859070268743,145567585764124651086032326859607139656,145567585764124651086032313664930735438,7847071661301932501611068821289856136799041841100191851873,80026626587476895032810458593740440368718432593309,17769480685308977279909234134115744,87335116170273627375210717070638984810561748755889,3208594061277071107950152349282371737341205233650207603727854474257853,9768875315852977288780003692827241829486192110,9768875315852977288780003691926513107919070704,960882895021021693240397912395776132102836766087472639]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1705319549789479977239191260634719343420372840085447424977093791176111870874061418450683514522189389906653901981230611503484870352919291258373701177713465669227129666083844357538532450529090509459375661465590727437362626949362694500464891030592220710677758679141573208384164599964598435973994031799209587024301505064739913458735934520274556391403325383460766613862050194786056475802750739240297068292616964104103095784562817116915876680050568617626148862503926343166729331607150510631523585484984719541084742458952988661699436386891842239285343440915726327411562279466972333361481052163218746170156413949867845098372777812128488769332575837945642361256508220797061246274985045157617335065331754631264896277209752568458156651601746098189799828969958927758944356867968874593666911392096835704604468961876677345695203472609013509864751111260989146446336271446062064853170938524832668151407901256069820951174654404395793251438299508731065171602193984024379601659100912458882996809893010484684955970162328823457500531681338923482687877302651685306318385011015224959271682273890267463019391770872680744895219274594887044364013511645054743086872925888643955639851862736521138677791524081631369250574611354088771255274900730749855781134924706495324314911544380239727195414701487291201568251041504420296709514385641980152263112547349110499402897460653734128010508337023837764297570836412578408435557956795011626994528001920839413006253610075683626381175092920230550276746695163027518474461569791915861076317342204540353203200712892307888272466677175792394264237441245640315261123416743821188150630817469722392733756491098909073786431507393782870843783086652755369454419174867357402593003327185500901866631148739672419076941171234284710086533388852993515383037041416108125031548489656938968745252126848028381491283577578876450830814549923438751863848797549342284540306701721799389247086511902317556785296049315003246690616835320924800756314409364188205682099468200601917701456750729672362808018280741047291056129263297183259267102345819215734325451707214294809440997739020281857792634067643678098999015009623955142442094022498871968877796737446277735766555766856124920873417865677956835701899917097803568843962068988737761672261454808536696354905895568192413765157206861473387777867557005706624985535202761996861479332159830803766191012708315805702965670882534384327636265999060637692929406817444089938069862554290661529450154004497162265006461492433852011217831526297261887122332732970346666369720546072247654897878513904445665128261286918970066088655200193302569899176663482815935131658288785170551457635362475931371572950880793659420882518370253734938753560621254436375200765677089880216403115376289475107735596023207695702455775508152744394871317216472417272974383313450587767287706465396834433750331458126431760057051398374286343117751608)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [255110503816039166782170812,697485223934707947375087287571473692282998411225884431,2169126060070464776229429864390,2169126060070735005430202656711,145567585764124651084897397760055994323,17769480684097247446996841611028436,80026626592924735973534937507910843783833159886815,162182935661866507622291343902002669538,1143465371569496733005747672975651547528155371987167208,1499414656778351642024026071242890714175717373676683139034383949827158384182503245487293622269,1644384645931983643583705772272580462864383]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 47284317116854498450694117492871547882321302309670301036510183389784950911066867140938134705227317449517392839809122816427232483879684035128275878678492843573434379599286981485746886341868383457052459020522939006357824121348343095865582875913664161642558197671630119289578735696564402938579252486333538153964860167295613874185209682636506603069120787156485463129075538489935975248649191334778215961247934005703045769502156600070591807445895225433145737245647473320637430890441018527294782583148391654764890495328066010296070814652951894334972000198115899920121982986700314530497720628310328023520702571310336657932546476734493729591880182974424667844308929180187840087360918741170039535419492670795074857033286250937614279241951955731238026848311322719010992149861735952976497987310677626403193237380253529987372273936604874025591001667498659280541799138788551463825604632680841793894192702766626708720826154273391641708816435063159306488915996468337519975955183949051280638897587536347804183425016091293393620625239644333234653342187191627154335530876383941957885170946514962726198629558749762665574748300677589191436268995472672837301496362958504461020424020118686875404997464928525754835921263032569359520523057975180541911384110759900010662835958603469662216356831345210215195742391027514925177291465678415923663498819849365472570073597224050512934458660457910974378737374101429959462381548809494325207637453522708377546320867110406746366233284727006671634272903231283458945421807313196864685938132105487262027422299717536902000859090474200034696831504686949716366903744656930099612375369307555225429477899249551829450627682875524213203958926124543400710657855354080803506576423600571404160652254999089525790905135879602154628768190457240506985632220435678948786377132355626253406590334288191282201203536657405289446509408821804538252144269468624881684011282754249208464749514933310003574835326488098166818200123080398584719517720162592587474109637066219173515894519864266492146650960429902550816415434119464181271595323474323270186277799761149205044409427630669828306857251223969603292456764686646944628249424127178700668264275314397160654164017029998074007057082161041996077561766525129684571248757418926854700043327878012138636081543839915743474134048642332746385004755633505219260711003056144950592330274663460585512857363263351213901063067616907192450553624985203660963764038003439974092879302928679324206455119022418435907858444978479142188236141491822264993321934147767510544627963307594443960232830116030867425121037511780413803534099129422004223279593012339830451573708928520620198084217855186719764038028946869712366133109043488370900563141749385777069090261534140213454694599023536641863982583803669105208877891771892210728053792990938448809095226200321728873747448378025574272435936727261014552481375396942157474324906310)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2720363305428445308,17769480684097247446996843221641380,17769480684097247446996840537286996,17038961821339975789274985685401509422831659349,17769480684097247446994653862062427,1192489662579709141696924305510105659369953,16949758840545853296708842665079219365820131824,730409932820487626651349440921407745854158483328231935]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 27432174723263100483161052611269159220038173121990884387060287412874259010222991314760512886265132719892043575183341319803433341500819902285051996280058489655187896735295686960173050010030621219978887114900940731490526478433279801443606617962374230665813742503929576367235525031988076488208613143921672572662966223983490750628894584057983797412565140834968372291196685379326225524700993963808504726565638775934410707819622848166202712577675432010837457182604864375157996625410554588406461391979933004520478882411733230285103554890925417663243661374037916841313709417080287058122382047940962581432335922877742567089209122960862692881853363548449477996170228526965180336746206607901245065748782873218299369471340086872584074593783505595058400381276260181633815462411680969999608312328820117588373937878704817881511355625241563309000499463813304522409363972337692246765322484358641960170673458452746143521928492275170558686376603477985405114419897539251936585300929552966672226507489449025729039723008296558857621425755277801571756770113383956129606312989070979781220657052939518440554551487846987128805387088594256481924492399216173294391735084834688377030561873762359377144481011765846478808911291475077324384099661090434498806251810254081676749137634173797687958172336895930389947296898204997884025517350483851366879043884200820626941123954976864231369087176211810111597257457364616417629977231380650800300879448302093813466955323568733361420570491601448879788686980228758824704018368759698300668223040602512230531384871931853927228879721556890427945367629094318602967755509800993427713874740326325272541593290446951289693936862804243640951294985931664930756073240753120594041021912984860741507731162606254511020640891292053246987961543163304744374072851918407202423796965020406809710155127469748458221163066611893119187612989379626032299293612804410197558378387817638784718947360014594379387570631910566928907352636239601310522829915671946043282149305973842752777931236403982079760891096401939786586199448697265182001328012533296357321611866032120588624242389202078930475580439366533010233727384140637408563951258255262150882790454575183699059195347513085809655058347927105111918737494144104298571850420229470762644061317949696608881523460160848750575580322949135772594743357555575551959965064502565205434614468224137346471846031194336015858346685868540825754440716725766624048255733082051860548308885605107352627921090213926911308632372691312522928593603685476631365678396844074877333932053215278133028703262347898348265408171181404729597567426706529038496832423081085703658693047371689591152981840895741397660667453055248162007666177250554002737183173200289017325905343871137477814914900880746161054395635213526426026233386069432425203623264736)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [264785896004695407253679001]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 410 s45 27136 (Replay.Compact.unpack 410 27136 1126373727076056089189121078587321140532725347147811511471873595806193289528290937628795065114704730958056373552308429839048048353628335720536844260196932461708460398688326014851448521194991520971865531954122959478269492638870678845376517580402498673607007743527394400409649672032949173333205783576834601858444724474855269109371053417212419042060152218790231180918859506982610769151796835509415713975673546045208234774149758490580054058705498813063356776227691736084903970999641399417900752119802092340364405246084800653300401029143189001906403294821255835826117029437024613377238558362780856770133633567692549647885267759777021298882632504076441329914065429358391768523205871310337160789828646479539059452388268800630190612899377249690496285673464529228579112143468042980389806386317318195871365136224076095967782398781737746794686066858120366575694978964467251384111392335776618647391852798004990977930947809646024533151092430045001612948823312982847228377225260928607053975004165761897196236298522074746005682606945617319595715338719464751108074388881759049287084166583709640006965025843707868271264752205264942044317126576997960607892597195860354010691395660452717178446839714911430928492185624629076911401582039133469891252526198692348160916365464594319758800089812816926785984967344091829542877383330541435725021013696090694377832401828509708765106504163391800666382736998607875994208436467890561022614958457179216327017473957244246256275555703901150302985110456233958220555234106756278068081481651651418334487029748852629557658757230078237101961998947769003134249853441844260483717394672165985890411775872608806190487331638478189340841963953217255361736910150856330916332371003794477035124722123488211077807365522014634095530921596603037757699093289263527009481658634165256012436383254130634302401171528323951482770103493978711539764141500231982789032405600912838446944203690379283746890719942057984976828535666645206592252676798667635190041908375042691083892164075413140651358973789655036188174319467156608511020101827027492216463511789844518214969695949208116690140864259915689703499195220751457769638185006078135918473188153023097435912814070968022238839344172223090469252234265362333224295949081350614598900480237994904)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert112446.Roots f) : Sat f 845789343247739142552692079452986769294310561882794922489302482944 := by
  have h := step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))) 27545
  rw [show get s46 27545 = 845789343247739142552692079452986769294310561882794922489302482944 by decide +kernel] at h
  exact h
end Packed112446
open Q7.Orbit112446
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have bit1 : assign z 109 = true := by
    have eq : assign z 109 = true ↔ Seen z 44 1 := cell (x:=44) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 85 = false := by
    have eq : assign z 85 = true ↔ Seen z 20 1 := cell (x:=20) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 82 = false := by
    have eq : assign z 82 = true ↔ Seen z 17 1 := cell (x:=17) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (845789343247739142552692079452986769294310561882794922489302482944 : Nat).testBit i → i=28 ∨ i=164 ∨ i=170 ∨ i=189 ∨ i=211 ∨ i=219 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (845789343247739142552692079452986769294310561882794922489302482944 : Nat) < 2^k := lt_of_lt_of_le (show (845789343247739142552692079452986769294310561882794922489302482944 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (845789343247739142552692079452986769294310561882794922489302482944 : Nat).testBit i.val → i.val=28 ∨ i.val=164 ∨ i.val=170 ∨ i.val=189 ∨ i.val=211 ∨ i.val=219 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
