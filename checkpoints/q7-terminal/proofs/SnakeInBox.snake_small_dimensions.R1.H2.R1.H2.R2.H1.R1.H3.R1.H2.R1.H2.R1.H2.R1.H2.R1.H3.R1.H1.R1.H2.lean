import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit033455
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 54 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 54) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 54 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 54, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 54, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 54 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit033455
namespace Q7.Orbit033455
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
    (ports : Ports p a b c d e len = [0, 54, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit033455
namespace Cert033455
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
end Cert033455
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
namespace Cert033455
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 2348851203))) (.fork (.fork (leaf 4496334851) (leaf 2348965891)) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 13087318147) (leaf 10939949187))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))
def trieLLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))
def RootsLLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLLR
def trieLLLLLL : Replay.Store := .fork trieLLLLLLL trieLLLLLLR
def RootsLLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLL
def trieLLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 108312969519237) (leaf 7231862348606289805445)) (.fork (leaf 1122313) (leaf 13745036271621)))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (leaf 40134926016521)))))
def trieLLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 79791760605869320014209030) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205)))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892))))))
def RootsLLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLRR
def trieLLLLLR : Replay.Store := .fork trieLLLLLRL trieLLLLLRR
def RootsLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLLR
def trieLLLLL : Replay.Store := .fork trieLLLLLL trieLLLLLR
def RootsLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLL
def trieLLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))))
def trieLLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 6346382602072256233604))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046280383705464964)) (.fork (leaf 7527046286980775231620) (.fork (leaf 14) (leaf 142))))))
def RootsLLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRLR
def trieLLLLRL : Replay.Store := .fork trieLLLLRLL trieLLLLRLR
def RootsLLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRL
def trieLLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2080514063) (leaf 668511196964823405281633452038)) (.fork (leaf 10671497359) (leaf 62266099888738968980766854))) (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 18143082831885) (leaf 26939175854093)))) (.fork (.fork (.fork (leaf 44531361898509) (leaf 18143082831881)) (.fork (leaf 26939175854089) (leaf 44531361898505))) (.fork (.fork (leaf 26940249612303) (leaf 44532435656719)) (.fork (leaf 44533509398543) (leaf 82209907429036952849055752)))))
def trieLLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417992845)) (.fork (leaf 97316511015053) (leaf 114908697059469))) (.fork (.fork (leaf 88520417992841) (leaf 97316511015049)) (.fork (leaf 114908697059465) (leaf 97317584773263)))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 114910844559503)) (.fork (leaf 7674638256168252833928) (leaf 1204243))) (.fork (.fork (leaf 12645793161219) (leaf 14844816416771)) (.fork (leaf 45631141994499) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835))))))
def RootsLLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRRR
def trieLLLLRR : Replay.Store := .fork trieLLLLRRL trieLLLLRRR
def RootsLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLRR
def trieLLLLR : Replay.Store := .fork trieLLLLRL trieLLLLRR
def RootsLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLLR
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def RootsLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLL
def trieLLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 116008611373187) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 15944596496403))) (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 29139004465171) (leaf 46731190509587)))))
def trieLLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 46732801122323) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340)) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091))))))
def RootsLLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLLR
def trieLLLRLL : Replay.Store := .fork trieLLLRLLL trieLLLRLLR
def RootsLLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLL
def trieLLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 6641530511650192507012)) (.fork (leaf 7822122132367603810436) (leaf 7822230220957885309074)))))
def trieLLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7822230218758660702340) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 30238247673875)) (.fork (leaf 47830433718291) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47832447000599)) (.fork (leaf 47830836371475) (leaf 47832446984211))) (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523))))))
def RootsLLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLRR
def trieLLLRLR : Replay.Store := .fork trieLLLRLRL trieLLLRLRR
def RootsLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRLR
def trieLLLRL : Replay.Store := .fork trieLLLRLL trieLLLRLR
def RootsLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRL
def trieLLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 118207768879251)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (leaf 118209782145171)))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 6715326495144419672198)) (.fork (leaf 7895918115861830975622) (leaf 7896026202252887867526))) (.fork (.fork (leaf 7896026205551422750854) (leaf 1253401)) (.fork (leaf 18143619768341) (leaf 13745439023113)))))
def trieLLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31337759301653) (leaf 48929945346069)) (.fork (leaf 18143619768329) (leaf 31338296188951))) (.fork (.fork (leaf 48930482233367) (leaf 31337759301641)) (.fork (leaf 48929945346057) (leaf 18143619751945)))) (.fork (.fork (.fork (leaf 31338296188949) (leaf 48930482233365)) (.fork (leaf 31337759285257) (leaf 48929945329673))) (.fork (.fork (leaf 48932092846101) (leaf 31338296188937)) (.fork (leaf 48930482233353) (.fork (leaf 48932092911641) (leaf 84626873552489231146975240))))))
def RootsLLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRLR
def trieLLLRRL : Replay.Store := .fork trieLLLRRLL trieLLLRRLR
def RootsLLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRL
def trieLLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)) (.fork (leaf 84122774184073) (leaf 101715094462613)))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307817394327)) (.fork (leaf 101715094462601) (leaf 119307280507017))) (.fork (.fork (leaf 119309428007063) (leaf 88520954912905)) (.fork (leaf 101715631349909) (.fork (leaf 119307817394325) (leaf 101715094446217))))))
def RootsLLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRL
def trieLLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 119309428072601) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771))) (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50029725442067) (.fork (leaf 50031738724379) (leaf 50029859659795))))))
def RootsLLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRRR
def trieLLLRRR : Replay.Store := .fork trieLLLRRRL trieLLLRRRR
def RootsLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRRR
def trieLLLRR : Replay.Store := .fork trieLLLRRL trieLLLRRR
def RootsLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLRR
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def RootsLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLLR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def RootsLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLL
def trieLLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50031738740763) (leaf 50031738707987)) (.fork (leaf 85231410240267290920763402) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 87421711769747)) (.fork (leaf 102815008792731) (leaf 120407194837147)))) (.fork (.fork (.fork (leaf 102814874558611) (leaf 120407060603027)) (.fork (leaf 120409073885339) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 6862900449933387776138)))))
def trieLLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)) (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226))) (.fork (.fork (leaf 1286173) (leaf 18143888236565)) (.fork (leaf 18143888236557) (leaf 33537319477275)))) (.fork (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 33537051025429) (leaf 33537051025421))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 18143888187405) (.fork (leaf 33537319477269) (leaf 51129505521685))))))
def RootsLLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLLR
def trieLLRLLL : Replay.Store := .fork trieLLRLLLL trieLLRLLLR
def RootsLLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLL
def trieLLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33537319477261) (leaf 51129505521677)) (.fork (leaf 51131384602653) (leaf 33537050976269))) (.fork (.fork (leaf 51129237020685) (leaf 51131384569877)) (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 88521223397525) (leaf 103914654638235)) (.fork (leaf 86322065875085) (leaf 103914386186389)))))
def trieLLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121508719730843) (leaf 88521223348365))) (.fork (.fork (leaf 103914386137229) (leaf 121506572181645)) (.fork (leaf 121508719730837) (leaf 121508719730829)))) (.fork (.fork (.fork (leaf 6936696433977169445004) (leaf 8117288054694580748428)) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 18144022454287) (leaf 18144022421519))))))
def RootsLLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLRR
def trieLLRLLR : Replay.Store := .fork trieLLRLLRL trieLLRLLRR
def RootsLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLLR
def trieLLRLL : Replay.Store := .fork trieLLRLLL trieLLRLLR
def RootsLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLL
def trieLLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34636831121423) (leaf 52229017165839)) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (.fork (leaf 52228882915343) (leaf 34636696838159)) (.fork (leaf 52228882882575) (leaf 52231030431759)))) (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 88521357615247)) (.fork (leaf 88521357582479) (leaf 105014166282383))) (.fork (.fork (leaf 122606352326799) (leaf 87421577519247)) (.fork (leaf 105014032031887) (leaf 122606218076303)))))
def trieLLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105014031999119) (leaf 122606218043535)) (.fork (leaf 122608365592719) (leaf 8191210140627843104918))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 35736342749213) (leaf 53328528793629)))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53330676293663) (leaf 18143888220177))) (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (.fork (leaf 53328528777233) (leaf 53330676293661))))))
def RootsLLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRLR
def trieLLRLRL : Replay.Store := .fork trieLLRLRLL trieLLRLRLR
def RootsLLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRL
def trieLLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 87045020344130017658339344) (leaf 87046200935750735069642768)) (.fork (leaf 87046201075363972919820304) (leaf 87046201075363972919787536)))) (.fork (.fork (.fork (leaf 88521357631641) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 106113677910169))) (.fork (.fork (leaf 123705863954585) (leaf 123708011454623)) (.fork (leaf 88521223381137) (leaf 106113677893777)))))
def trieLLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 106113677861009)) (.fork (leaf 123705863905425) (leaf 123708011454609))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 23642117529603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 98417364983939) (leaf 124805644050563))))))
def RootsLLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRRR
def trieLLRLRR : Replay.Store := .fork trieLLRLRRL trieLLRLRRR
def RootsLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLRR
def trieLLRLR : Replay.Store := .fork trieLLRLRL trieLLRLRR
def RootsLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRLR
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def RootsLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRL
def trieLLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019452690563) (leaf 98417499201667)) (.fork (leaf 124805778268291) (leaf 98417767637123))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523)))) (.fork (.fork (.fork (leaf 29139809902627) (leaf 55528088969251)) (.fork (leaf 29140078338083) (leaf 55528357404707))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477)))))
def trieLLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)))) (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 125905692598437))))))
def RootsLLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLLR
def trieLLRRLL : Replay.Store := .fork trieLLRRLLL trieLLRRLLR
def RootsLLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLL
def trieLLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052)))) (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113556504708) (leaf 8412526040113757855876))) (.fork (.fork (leaf 1368103) (leaf 30239321546787)) (.fork (leaf 56627600613411) (leaf 56628540153895)))))
def trieLLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120685952352403462) (leaf 100616656707747))) (.fork (.fork (leaf 127004935774371) (leaf 127005875314855)) (.fork (leaf 127005875298467) (leaf 6715398561535624495238)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 8486322024707362447494)) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (.fork (leaf 26940786663461) (leaf 22542605918217)) (.fork (leaf 57727112241189) (.fork (leaf 31339370061863) (leaf 26940786663433))))))
def RootsLLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLRR
def trieLLRRLR : Replay.Store := .fork trieLLRRLRL trieLLRRLRR
def RootsLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRLR
def trieLLRRL : Replay.Store := .fork trieLLRRLL trieLLRRLR
def RootsLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRL
def trieLLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57727649128487) (leaf 31338833174537)) (.fork (leaf 57727112241161) (leaf 26940786647049))) (.fork (.fork (leaf 57727649128485) (leaf 31338833158153)) (.fork (leaf 57728185999397) (leaf 57727112224777)))) (.fork (.fork (.fork (leaf 31339370061833) (leaf 57728186064937)) (.fork (leaf 57727649128457) (leaf 57728185999369))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))))
def trieLLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (leaf 101716168335525))) (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716705222823) (leaf 97318121824393)))) (.fork (.fork (.fork (leaf 128104984289447) (leaf 101716168335497)) (.fork (leaf 128104447402121) (leaf 101716705222821))) (.fork (.fork (leaf 97318121808009) (leaf 128104984289445)) (.fork (leaf 101716168319113) (.fork (leaf 128104447385737) (leaf 128105521225897))))))
def RootsLLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRLR
def trieLLRRRL : Replay.Store := .fork trieLLRRRLL trieLLRRRLR
def RootsLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRL
def trieLLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))) (.fork (.fork (.fork (leaf 1400875) (leaf 32438613270563)) (.fork (leaf 58826892337187) (leaf 58827831877675))) (.fork (.fork (leaf 58827831861283) (leaf 90067113590792198824411146)) (.fork (leaf 90068884478223274941366282) (.fork (leaf 90068884532267570048622602) (leaf 90068884532267569981440010))))))
def RootsLLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLLRRRRL
def trieLLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102815948431523) (leaf 129204227498147)) (.fork (leaf 129205167038635) (leaf 129205167022243))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (leaf 8633913991695749628042)))) (.fork (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 33538393350187) (leaf 26941055131661))) (.fork (.fork (leaf 59926672416811) (leaf 24741897609229)) (.fork (leaf 59926403964965) (.fork (leaf 59926403964941) (leaf 26941055082509))))))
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
def trieLRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59926672416805) (leaf 59927477755949)) (.fork (leaf 59926672416781) (leaf 33538124849165))) (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 97318390292645) (leaf 103915728511147)) (.fork (leaf 97318390292621) (leaf 130304007577771)))))
def trieLRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 97318390243469) (leaf 130304007577765)))) (.fork (.fork (.fork (leaf 130304007577741) (leaf 103915460010125)) (.fork (leaf 130304812884133) (leaf 130303739076749))) (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))))
def RootsLRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLLR
def trieLRLLLL : Replay.Store := .fork trieLRLLLLL trieLRLLLLR
def RootsLRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLL
def trieLRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1450033) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 35737416572945) (leaf 62126769446953)) (.fork (leaf 91882494582086001678942224) (leaf 91882494649641645491191824))) (.fork (.fork (leaf 91882494649641645491159056) (leaf 106114751766697)) (.fork (leaf 97318390276241) (leaf 132503030833321)))))
def trieLRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132503030833297) (leaf 106114751733905))) (.fork (.fork (leaf 132504104607913) (leaf 132503030800529)) (.fork (leaf 132504104607889) (leaf 8855301943827497320616)))) (.fork (.fork (.fork (leaf 8855234388183685070992) (leaf 8855301943827497320592)) (.fork (leaf 8855301943827497287824) (leaf 1466419))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 63225878470707))))))
def RootsLRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLRR
def trieLRLLLR : Replay.Store := .fork trieLRLLLRL trieLRLLLRR
def RootsLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLLR
def trieLRLLL : Replay.Store := .fork trieLRLLLL trieLRLLLR
def RootsLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLL
def trieLRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225610002467) (leaf 63225610002451)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (leaf 133602810945683)))) (.fork (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 6863008549520194945170)) (.fork (leaf 1482805) (leaf 33538930286643)))))
def trieLRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31339638579221) (leaf 33538661834789)) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (.fork (leaf 33538930286629) (leaf 33538930286613)) (.fork (leaf 31339638464533) (leaf 33538661720085)))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 103916265447603) (.fork (leaf 101716973740197) (leaf 101716973740181))))))
def RootsLRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRLR
def trieLRLLRL : Replay.Store := .fork trieLRLLRLL trieLRLLRLR
def RootsLRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRL
def trieLRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103915996995749) (leaf 103915996995733)) (.fork (leaf 99517816152213) (leaf 103916265447589))) (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 134702591025301) (leaf 103915996881045)))) (.fork (.fork (.fork (leaf 134702859460757) (leaf 134702322458773)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))))
def trieLRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1499191) (leaf 31339772796951)) (.fork (leaf 34638441930775) (leaf 30239992635415))) (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 101717107957911))) (.fork (.fork (leaf 105015777091751) (leaf 105015777091735)) (.fork (leaf 135802505339063) (.fork (leaf 101717107859607) (leaf 105015642841255))))))
def RootsLRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRRR
def trieLRLLRR : Replay.Store := .fork trieLRLLRRL trieLRLLRRR
def RootsLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLRR
def trieLRLLR : Replay.Store := .fork trieLRLLRL trieLRLLRR
def RootsLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLLR
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def RootsLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLL
def trieLRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105015642841239) (leaf 100617327796375)) (.fork (leaf 105015642742935) (leaf 135802505322663))) (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 31339772813353) (leaf 31339772813337)))))
def trieLRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (leaf 35737953542185)))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))))))
def RootsLRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLLR
def trieLRLRLL : Replay.Store := .fork trieLRLRLLL trieLRLRLLR
def RootsLRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLL
def trieLRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94298575369917379513745432) (leaf 94300641436780481776877608)) (.fork (leaf 94300641405253634983526424) (leaf 94300641436780481776779288))) (.fork (.fork (leaf 94300641436780481642561560) (leaf 106115288719541)) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 106115288703145)))))
def trieLRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 106115288604825)) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 7084382990303170461848)) (.fork (leaf 9150449853405433594024) (leaf 9150449853405433594008))) (.fork (.fork (leaf 9150418326558640242840) (leaf 9150449853405433495704)) (.fork (leaf 9150449853405299277976) (.fork (leaf 1531963) (leaf 34638710399003))))))
def RootsLRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLRR
def trieLRLRLR : Replay.Store := .fork trieLRLRLRL trieLRLRLRR
def RootsLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRLR
def trieLRLRL : Replay.Store := .fork trieLRLRLL trieLRLRLR
def RootsLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRL
def trieLRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 33539064487963) (leaf 34638576115755)) (.fork (leaf 34638576115739) (leaf 34638576050203))) (.fork (.fork (leaf 67624193450011) (leaf 32439015923739)) (.fork (leaf 67623924883483) (leaf 94902964506261946789871642)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 105016045559987)) (.fork (leaf 105016045559979) (leaf 105016045559963)))))
def trieLRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138001528627387) (leaf 138001394393259)) (.fork (leaf 105015911276715) (leaf 105015911211163))) (.fork (.fork (leaf 138001528610987) (leaf 102816351084699)) (.fork (leaf 138001260044443) (leaf 7010609527555859234970)))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 35738222026781))))))
def RootsLRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRLR
def trieLRLRRL : Replay.Store := .fork trieLRLRRLL trieLRLRRLR
def RootsLRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRL
def trieLRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723839311931) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 33538661785629)) (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373))))))
def RootsLRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRL
def trieLRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95507501207548606221221916) (leaf 95509714830349899919687724)) (.fork (leaf 95509714830349899919622172) (leaf 95509714816837451367415836))) (.fork (.fork (leaf 106115557187765) (leaf 106115557187757)) (.fork (leaf 106115557187741) (leaf 139101174472891)))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 139100906021045) (leaf 103916399599773))) (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))))
def RootsLRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRRR
def trieLRLRRR : Replay.Store := .fork trieLRLRRRL trieLRLRRRR
def RootsLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRRR
def trieLRLRR : Replay.Store := .fork trieLRLRRL trieLRLRRR
def RootsLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLRR
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def RootsLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRLR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def RootsLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRL
def trieLRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (leaf 103915996946589))) (.fork (.fork (leaf 139100905971885) (leaf 139100905971869)) (.fork (leaf 139100905906333) (leaf 7084401006900703232156)))) (.fork (.fork (.fork (leaf 9298023808194401697964) (leaf 9298023808194401697948)) (.fork (leaf 9298023808194401632412) (leaf 9298010295745849426076))) (.fork (.fork (leaf 9298023808193998979228) (leaf 1564735)) (.fork (leaf 35738356244535) (leaf 35738356244511)))))
def trieLRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 34638576148511))) (.fork (.fork (leaf 69823216705591) (leaf 69823216705567)) (.fork (leaf 69823216672799) (leaf 96114251527134608856825886)))) (.fork (.fork (.fork (leaf 96114251527134608588390430) (leaf 96114251522628260181950494)) (.fork (leaf 106115691405495) (leaf 106115691405471))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 140200686117023) (leaf 105015911309471))))))
def RootsLRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLLR
def trieLRRLLL : Replay.Store := .fork trieLRRLLLL trieLRRLLLR
def RootsLRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLL
def trieLRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 140200551866527)) (.fork (leaf 140200551833759) (leaf 7084410014100092207262))) (.fork (.fork (leaf 9371810785588751548590) (leaf 9371810785588751483038)) (.fork (leaf 9371810785588483047582) (leaf 9371806279240076607646)))) (.fork (.fork (.fork (leaf 1581121) (leaf 35738356260913)) (.fork (leaf 35738356260897) (leaf 70922862583869))) (.fork (.fork (leaf 35738356228129) (leaf 70922862583865)) (.fork (leaf 35738356162593) (leaf 70922862583857)))))
def trieLRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70922862583841) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 35738221944865))) (.fork (.fork (leaf 70922862567473) (leaf 70922862567457)) (.fork (leaf 35737953509409) (leaf 70922862534705)))) (.fork (.fork (.fork (leaf 70922862534689) (leaf 70922862469153)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 106115691421873))))))
def RootsLRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLRR
def trieLRRLLR : Replay.Store := .fork trieLRRLLRL trieLRRLLRR
def RootsLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLLR
def trieLRRLL : Replay.Store := .fork trieLRRLLL trieLRRLLR
def RootsLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLL
def trieLRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141300197744829) (leaf 106115691389105)) (.fork (leaf 106115691389089) (leaf 141300197744825))) (.fork (.fork (leaf 106115691323553) (leaf 141300197744817)) (.fork (leaf 141300197744801) (leaf 106115557171377)))) (.fork (.fork (.fork (leaf 141300197728441) (leaf 106115557105825)) (.fork (leaf 141300197728433) (leaf 141300197728417))) (.fork (.fork (leaf 141300197695665) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)))))
def trieLRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (leaf 1597507))) (.fork (.fork (leaf 39037293846531) (leaf 54430456635395)) (.fork (leaf 41236451319811) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 97322144410151951708749891)) (.fork (leaf 109414629007491) (leaf 111613652263043))) (.fork (.fork (leaf 116011698774147) (leaf 124807791796355)) (.fork (leaf 111613786480771) (.fork (leaf 116011832991875) (leaf 124807926014083))))))
def RootsLRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRLR
def trieLRRLRL : Replay.Store := .fork trieLRRLRLL trieLRRLRLR
def RootsLRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRL
def trieLRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116012101427331) (leaf 124808194449539)) (.fork (leaf 8338874188302428700867) (leaf 1613893))) (.fork (.fork (leaf 42336097181763) (leaf 46734143692867)) (.fork (leaf 55530236715075) (leaf 46734412128323)))) (.fork (.fork (.fork (leaf 55530505150531) (leaf 55531042021443)) (.fork (leaf 46734412161093) (leaf 55530505183301))) (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (leaf 55530236715013)))))
def trieLRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (leaf 55531042021381))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 112713432342723) (leaf 117111478853827)))) (.fork (.fork (.fork (leaf 125907571876035) (leaf 117111747289283)) (.fork (leaf 125907840311491) (leaf 125908377182403))) (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))))
def RootsLRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRRR
def trieLRRLRR : Replay.Store := .fork trieLRRLRRL trieLRRLRRR
def RootsLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLRR
def trieLRRLR : Replay.Store := .fork trieLRRLRL trieLRRLRR
def RootsLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRLR
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def RootsLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRL
def trieLRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)))) (.fork (.fork (.fork (leaf 8412670172895966150788) (leaf 8412670172896167501956)) (.fork (leaf 1630279) (leaf 47833655337027))) (.fork (.fork (leaf 56629748359235) (leaf 56630687899719)) (.fork (leaf 56630687883331) (leaf 98530627489893313900199942)))))
def trieLRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 98531217821735768226848774)) (.fork (leaf 98531217821735768159698950) (leaf 118210990497987))) (.fork (.fork (leaf 127007083520195) (leaf 127008023060679)) (.fork (leaf 127008023044291) (leaf 7896134315035445444742)))) (.fork (.fork (.fork (leaf 8486430125394151096454) (leaf 8486466157489772093574)) (.fork (leaf 8486466157489704943750) (leaf 1646665))) (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 57729796874311))))))
def RootsLRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLLR
def trieLRRRLL : Replay.Store := .fork trieLRRRLLL trieLRRRLLR
def RootsLRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLL
def trieLRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 57729259986953)) (.fork (leaf 57729796874309) (leaf 44535120437257))) (.fork (.fork (leaf 48933166948361) (leaf 57729259970569)) (.fork (leaf 57730333810761) (leaf 57729796874249)))) (.fork (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)))))
def trieLRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128106595147913) (leaf 119311039013061)))) (.fork (.fork (.fork (leaf 128107132035269) (leaf 114912455598217)) (.fork (leaf 128107668906181) (leaf 119310502109321))) (.fork (.fork (leaf 128106595131529) (leaf 128107668971721)) (.fork (leaf 119311039013001) (.fork (leaf 128107132035209) (leaf 128107668906121))))))
def RootsLRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLRR
def trieLRRRLR : Replay.Store := .fork trieLRRRLRL trieLRRRLRR
def RootsLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRLR
def trieLRRRL : Replay.Store := .fork trieLRRRLL trieLRRRLR
def RootsLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRL
def trieLRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443769540) (leaf 7969930299079227113608)) (.fork (leaf 8560226109437932765320) (leaf 8560262138234951729288))) (.fork (.fork (leaf 8560262142083443769480) (leaf 8560262142083443753096)) (.fork (leaf 1663051) (leaf 50032947060803)))) (.fork (.fork (.fork (leaf 58829040083011) (leaf 58829979623499)) (.fork (leaf 99739700883462732043010058) (leaf 99740291179273090748661770))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 120410282221763)) (.fork (leaf 129206375243971) (leaf 129207314784459)))))
def trieLRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129207314768067) (leaf 8043708269824413548682)) (.fork (leaf 8634004080183119200394) (leaf 8634058124478226456714))) (.fork (.fork (leaf 8634058124478159274122) (leaf 1679437)) (.fork (leaf 44535388921925) (leaf 59928820162635)))) (.fork (.fork (.fork (leaf 44535388921869) (leaf 59928551710789)) (.fork (leaf 42336231399437) (leaf 51132458688525))) (.fork (.fork (leaf 59928551710733) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 59929625501773) (leaf 59928820162573))))))
def RootsLRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRLR
def trieLRRRRL : Replay.Store := .fork trieLRRRRLL trieLRRRRLR
def RootsLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRL
def trieLRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 51132458639373)) (.fork (leaf 59928551661581) (leaf 59929625468941))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))))
def RootsLRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieLRRRRRL
def trieLRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 121510062301381) (leaf 130306155323589))) (.fork (.fork (leaf 114912724033677) (leaf 130306960662733)) (.fork (leaf 121510062301325) (leaf 130306155323533)))) (.fork (.fork (.fork (leaf 130306960629957) (leaf 121509793800333)) (.fork (leaf 130305886822541) (leaf 130306960629901))) (.fork (.fork (leaf 8707854109071898132676) (leaf 8117504253868195217548)) (.fork (leaf 8707800064226900869260) (.fork (leaf 8707854109071898132620) (leaf 8707854107422429315212))))))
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
def trieRLLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 1712209)) (.fork (leaf 53331750395977) (leaf 62127843418185))) (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 53331750363153) (leaf 62128917192721)) (.fork (leaf 101553901283135817486237712) (leaf 101553901350691461298487312))) (.fork (.fork (leaf 101553901350691461298454544) (leaf 123709085556937)) (.fork (leaf 132505178579145) (leaf 114912724066449)))))
def trieRLLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 8855446076609906966672)) (.fork (leaf 8855446076609906933904) (leaf 1728595))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530563) (.fork (leaf 63227623530515) (leaf 63228026216531))))))
def RootsRLLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLLR
def trieRLLLLL : Replay.Store := .fork trieRLLLLLL trieRLLLLLR
def RootsRLLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLL
def trieRLLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63227757748291) (leaf 63227757748243)) (.fork (leaf 63228026183747) (leaf 63228026183699))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691523) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909251)) (.fork (leaf 133605092909203) (leaf 133605361344707))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51133264076883)))))
def trieRLLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 48933972369429) (leaf 51132995625029)) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237843) (.fork (leaf 119311307530437) (leaf 119311307530389))))))
def RootsRLLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLRR
def trieRLLLLR : Replay.Store := .fork trieRLLLLRL trieRLLLLRR
def RootsRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLLR
def trieRLLLL : Replay.Store := .fork trieRLLLLL trieRLLLLR
def RootsRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLL
def trieRLLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330785989) (leaf 121510330785941)) (.fork (leaf 117112149942421) (leaf 121510599237829))) (.fork (.fork (leaf 121510599237781) (leaf 119311307415701)) (.fork (leaf 134704738771093) (leaf 121510330671253)))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 134704470204565)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))
def trieRLLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775720983)) (.fork (leaf 48934106488855) (leaf 65426915254295))) (.fork (.fork (leaf 47834326425623) (leaf 52232641372183)) (.fork (leaf 65427317907479) (leaf 65426780905495)))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 122610110882003) (.fork (leaf 119311441748167) (leaf 122610110881991))))))
def RootsRLLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRLR
def trieRLLLRL : Replay.Store := .fork trieRLLLRLL trieRLLLRLR
def RootsRLLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRL
def trieRLLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804653084887) (leaf 122610110881943)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 135804653068439) (leaf 135804116066455)) (.fork (leaf 9076798002144061571270) (leaf 8191327264458147414166))) (.fork (.fork (leaf 9076798002144061571222) (leaf 9076770979996205891734)) (.fork (leaf 9076798002144061472918) (leaf 9076798001593970114710)))))
def trieRLLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 48934106603593) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 53332287348809)) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (leaf 53332287332425))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))))
def RootsRLLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRRR
def trieRLLLRR : Replay.Store := .fork trieRLLLRRL trieRLLLRRR
def RootsRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLRR
def trieRLLLR : Replay.Store := .fork trieRLLLRL trieRLLLRR
def RootsRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLLR
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def RootsRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLL
def trieRLLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584074776)) (.fork (leaf 103972048137830297449857048) (leaf 123709622509781)))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043081) (leaf 119311441666201)))))
def trieRLLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))))))
def RootsRLLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLLR
def trieRLLRLL : Replay.Store := .fork trieRLLRLLL trieRLLRLLR
def RootsRLLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLL
def trieRLLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 52233044189211)) (.fork (leaf 52232909905995) (leaf 52232909840411))) (.fork (.fork (leaf 67626341195803) (leaf 50033349713947)) (.fork (leaf 67626072629275) (leaf 104576584825608357357961290)))) (.fork (.fork (.fork (leaf 104575551798932480008470554) (leaf 104576584825608357357961242)) (.fork (leaf 104576584825608357357895706) (leaf 104576584816600607743361050))) (.fork (.fork (leaf 104576584825607806998102042) (leaf 122610379350227)) (.fork (leaf 122610379350219) (leaf 138003676373211)))))
def trieRLLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733439179)) (.fork (leaf 121510733439131) (leaf 138003542139083))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245066955) (leaf 122610245066907)))) (.fork (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 138003676356763) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675210) (leaf 8191345281055680184474)) (.fork (leaf 9224371956933029675162) (.fork (leaf 9224371956933029609626) (leaf 9224362949183415074970))))))
def RootsRLLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLRR
def trieRLLRLR : Replay.Store := .fork trieRLLRLRL trieRLLRLRR
def RootsRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRLR
def trieRLLRL : Replay.Store := .fork trieRLLRLL trieRLLRLR
def RootsRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRL
def trieRLLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224371956382669815962) (leaf 1810525)) (.fork (leaf 53332555817045) (leaf 53332555817037))) (.fork (.fork (leaf 68725987057755) (leaf 53332555816989)) (.fork (leaf 51133398294605) (leaf 68725718605909)))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605901)) (.fork (leaf 51133398229021) (leaf 68725718605853))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057741)))))
def trieRLLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (leaf 105181121531399715726983196)))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 105181121517887267174711324)) (.fork (leaf 105181121531399715324264476) (leaf 123709890978005))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 123709890977949) (.fork (leaf 121510733455565) (leaf 139103053766869))))))
def RootsRLLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRLR
def trieRLLRRL : Replay.Store := .fork trieRLLRRLL trieRLLRRLR
def RootsRLLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRL
def trieRLLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510733455517) (leaf 139103053766861)) (.fork (leaf 121510733389981) (leaf 139103053766813))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 9298167940976811344076) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))))
def RootsRLLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRL
def trieRLLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (leaf 1826911))) (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 53332690034719) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451415) (leaf 52232909938719))) (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 105785658228184424395685918) (.fork (leaf 105785658223678075989245982) (leaf 123710025195735))))))
def RootsRLLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRRR
def trieRLLRRR : Replay.Store := .fork trieRLLRRRL trieRLLRRRR
def RootsRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRRR
def trieRLLRR : Replay.Store := .fork trieRLLRRL trieRLLRRR
def RootsRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLRR
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def RootsRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLLR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def RootsRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLL
def trieRLRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 53332690051153)))))
def trieRLRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70925010329693) (leaf 53332690051105)) (.fork (leaf 70925010329689) (leaf 53332690018337))) (.fork (.fork (leaf 70925010329681) (leaf 53332689952801)) (.fork (leaf 70925010329633) (leaf 70925010313305)))) (.fork (.fork (.fork (leaf 53332555800609) (leaf 70925010313297)) (.fork (leaf 53332555735073) (leaf 70925010313249))) (.fork (.fork (leaf 70925010280529) (leaf 53332287299617)) (.fork (leaf 70925010280481) (.fork (leaf 70925010214945) (leaf 106390194929471084095537232))))))
def RootsRLRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLLR
def trieRLRLLL : Replay.Store := .fork trieRLRLLLL trieRLRLLLR
def RootsRLRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLL
def trieRLRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 123710025212113) (leaf 141302345490653)))) (.fork (.fork (.fork (leaf 123710025212065) (leaf 123710025179345)) (.fork (leaf 141302345490649) (leaf 123710025179297))) (.fork (.fork (leaf 141302345490641) (leaf 123710025113761)) (.fork (leaf 141302345490593) (leaf 123709890961617)))))
def trieRLRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141302345474265) (leaf 123709890961569)) (.fork (leaf 141302345474257) (leaf 123709890896033))) (.fork (.fork (leaf 141302345474209) (leaf 141302345441489)) (.fork (leaf 141302345441441) (leaf 141302345375905)))) (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 1859683) (.fork (leaf 63228831637603) (leaf 63229100073059))))))
def RootsRLRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLRR
def trieRLRLLR : Replay.Store := .fork trieRLRLLRL trieRLRLLRR
def RootsRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLLR
def trieRLRLL : Replay.Store := .fork trieRLRLLL trieRLRLLR
def RootsRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLL
def trieRLRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63228697403459) (leaf 63228697403427)) (.fork (leaf 63228831621187) (leaf 63228831621155))) (.fork (.fork (leaf 63229100056643) (leaf 63229100056611)) (.fork (leaf 106993846205060452603936802) (leaf 133606166798563)))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564419)) (.fork (leaf 133606032564387) (leaf 133606166782147))) (.fork (.fork (leaf 133606166782115) (leaf 133606435217603)) (.fork (leaf 133606435217571) (leaf 8634112179769926238370)))))
def trieRLRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430972003)) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 55531981545509) (leaf 59930430971973)))) (.fork (.fork (.fork (leaf 59930430971941) (leaf 57731139018789)) (.fork (leaf 59930162274341) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))))))
def RootsRLRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRLR
def trieRLRLRL : Replay.Store := .fork trieRLRLRLL trieRLRLRLR
def RootsRLRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRL
def trieRLRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 128108474425541)) (.fork (leaf 128108474425509) (leaf 130307497681093))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132933) (leaf 130307766132901)))) (.fork (.fork (.fork (leaf 134705812644037) (leaf 128108474179749)) (.fork (leaf 134706081079493) (leaf 134706081079461))) (.fork (.fork (leaf 130307497435301) (leaf 134705543946405)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))))
def trieRLRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 61029942616135) (leaf 61029942616103)))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65428391780391) (leaf 61029808136231))) (.fork (.fork (leaf 108203214755541699262988326) (leaf 131407277777123)) (.fork (leaf 135805726957799) (.fork (leaf 131407277777095) (leaf 131407277777063))))))
def RootsRLRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRRR
def trieRLRLRR : Replay.Store := .fork trieRLRLRRL trieRLRLRRR
def RootsRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLRR
def trieRLRLR : Replay.Store := .fork trieRLRLRL trieRLRLRR
def RootsRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRLR
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def RootsRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRL
def trieRLRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805726941383) (leaf 135805726941351))) (.fork (.fork (leaf 131407143297191) (leaf 9076843046387410583718)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 57731273498697) (leaf 57731273498665)) (.fork (leaf 66527500755017) (leaf 66527500754985))) (.fork (.fork (leaf 57731273269289) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 62129454227497)))))
def trieRLRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (leaf 108807751488355205487820872)))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)) (.fork (leaf 136904835916005) (leaf 128108608659657))) (.fork (.fork (leaf 128108608659625) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301))))))
def RootsRLRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLLR
def trieRLRRLL : Replay.Store := .fork trieRLRRLLL trieRLRRLLR
def RootsRLRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLL
def trieRLRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 9150666052579048063176)) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048))) (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (leaf 61030211084387)))))
def trieRLRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 61030211084331)) (.fork (leaf 61030076801099) (leaf 61030076801067))) (.fork (.fork (leaf 61030076604459) (leaf 109412288167125515646877738)) (.fork (leaf 131407546245347) (leaf 138004750246123)))) (.fork (.fork (.fork (leaf 131407546245323) (leaf 131407546245291)) (.fork (leaf 131407411962059) (leaf 131407411962027))) (.fork (.fork (leaf 138004750229707) (leaf 138004750229675)) (.fork (leaf 131407411765419) (.fork (leaf 9224435015574619766954) (leaf 1941613))))))
def RootsRLRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLRR
def trieRLRRLR : Replay.Store := .fork trieRLRRLRL trieRLRRLRR
def RootsRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRLR
def trieRLRRL : Replay.Store := .fork trieRLRRLL trieRLRRLR
def RootsRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRL
def trieRLRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792478821) (leaf 59930565189709)) (.fork (leaf 59930565189677) (leaf 68726792478797))) (.fork (.fork (leaf 68726792478765) (leaf 59930564993069)) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005)))))
def trieRLRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228)) (.fork (leaf 110016824881924623630434348) (leaf 139104127639781))) (.fork (.fork (leaf 130307900350669) (leaf 130307900350637)) (.fork (leaf 139104127639757) (leaf 139104127639725)))) (.fork (.fork (.fork (leaf 130307900154029) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 139104127590573))))))
def RootsRLRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRLR
def trieRLRRRL : Replay.Store := .fork trieRLRRRLL trieRLRRRLR
def RootsRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRL
def trieRLRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 110) (leaf 238)))) (.fork (.fork (.fork (leaf 7584211051) (leaf 7584211047)) (.fork (leaf 8523751535) (leaf 7449960551))) (.fork (.fork (leaf 8523735147) (leaf 8523735143)) (.fork (leaf 906210194052786852395701878830) (.fork (leaf 16175194347) (leaf 16175194343))))))
def RootsRLRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRLRRRRL
def trieRLRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 17114734831) (leaf 16040943847)) (.fork (leaf 17114718443) (leaf 17114718439))) (.fork (.fork (leaf 76775645059173302417342638) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 70926084202605)))) (.fork (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 70926084202601) (leaf 62129856913489))) (.fork (.fork (leaf 62129856913457) (leaf 70926084202577)) (.fork (leaf 70926084202545) (.fork (leaf 62129856716849) (leaf 111225898279994892218925104))))))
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
def trieRRLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192107241) (leaf 141303419363565)) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (.fork (leaf 141303419363561) (leaf 132507192074449)) (.fork (leaf 132507192074417) (leaf 141303419363537)))) (.fork (.fork (.fork (leaf 141303419363505) (leaf 132507191877809)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267)))))
def trieRRLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))))))
def RootsRRLLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLLR
def trieRRLLLL : Replay.Store := .fork trieRRLLLLL trieRRLLLLR
def RootsRRLLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLL
def trieRRLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))))
def trieRRLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (.fork (leaf 64329148571733) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 139104933028083)))) (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))))))
def RootsRRLLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLRR
def trieRRLLLR : Replay.Store := .fork trieRRLLLRL trieRRLLLRR
def RootsRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLLR
def trieRRLLL : Replay.Store := .fork trieRRLLLL trieRRLLLR
def RootsRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLL
def trieRRLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215895)))) (.fork (.fork (.fork (leaf 65428660215863) (leaf 65428660084791)) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421719) (leaf 140204310421687)))))
def trieRRLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995376855) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 9372063017957162926262))) (.fork (.fork (leaf 2039929) (leaf 70926621139033)) (.fork (leaf 66528440295513) (leaf 66528305946681)))) (.fork (.fork (.fork (leaf 70926621024345) (leaf 70926621024313)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 141303956300009))))))
def RootsRRLLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRLR
def trieRRLLRL : Replay.Store := .fork trieRRLLRLL trieRRLLRLR
def RootsRRLLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRL
def trieRRLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956299993) (leaf 141303956299961)) (.fork (leaf 136905775456473) (leaf 136905775456441))) (.fork (.fork (leaf 136905775325369) (leaf 141303956283625)) (.fork (leaf 141303956283609) (leaf 141303956283577)))) (.fork (.fork (.fork (leaf 141303956185305) (leaf 141303956185273)) (.fork (leaf 141303956054201) (leaf 136904835801273))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))))
def trieRRLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504219)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067032763))))))
def RootsRRLLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRRR
def trieRRLLRR : Replay.Store := .fork trieRRLLRRL trieRRLLRRR
def RootsRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLRR
def trieRRLLR : Replay.Store := .fork trieRRLLRL trieRRLLRR
def RootsRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLLR
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def RootsRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLL
def trieRRLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665179) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (leaf 70926889607277)))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 70926889607229)) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (.fork (leaf 70926889558125) (leaf 70926889492573)) (.fork (leaf 70926889492541) (leaf 70926889361469)))))
def trieRRLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792364093) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))) (.fork (.fork (.fork (leaf 141304224768221) (leaf 141304224768189)) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (.fork (leaf 139105067049149) (leaf 141304224719085)) (.fork (leaf 141304224719069) (.fork (leaf 141304224719037) (leaf 141304224653533))))))
def RootsRRLRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLLR
def trieRRLRLL : Replay.Store := .fork trieRRLRLLL trieRRLRLLR
def RootsRRLRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLL
def trieRRLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 139104664527037) (leaf 139104664395965))) (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))) (.fork (.fork (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)) (.fork (leaf 9445872510601273245884) (leaf 2089087))) (.fork (.fork (leaf 70927023825007) (leaf 70927023792239)) (.fork (leaf 70927023726687) (leaf 70927023726655)))))
def trieRRLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 69826438225983)) (.fork (leaf 115457138711704186634616894) (leaf 141304358985967))) (.fork (.fork (leaf 141304358953199) (leaf 141304358887647)) (.fork (leaf 141304358887615) (leaf 140204578824415)))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204310388959)) (.fork (leaf 140204310388927) (leaf 140203773386943))) (.fork (.fork (leaf 9445881521099733975230) (leaf 2105473)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841377) (leaf 70927023841345))))))
def RootsRRLRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLRR
def trieRRLRLR : Replay.Store := .fork trieRRLRLRL trieRRLRLRR
def RootsRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRLR
def trieRRLRL : Replay.Store := .fork trieRRLRLL trieRRLRLR
def RootsRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRL
def trieRRLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))) (.fork (.fork (leaf 70926084087873) (leaf 116061638510497148659695712)) (.fork (leaf 116061638510497148122693696) (leaf 116061638510494949099438144)))))
def trieRRLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141304359002361) (leaf 141304359002337)) (.fork (leaf 141304359002305) (leaf 141304358969569))) (.fork (.fork (leaf 141304358969537) (leaf 141304358772929)) (.fork (leaf 141304224751857) (leaf 141304224751841)))) (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224686305)) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 9482770506747171700960))))))
def RootsRRLRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRLR
def trieRRLRRL : Replay.Store := .fork trieRRLRRLL trieRRLRRLR
def RootsRRLRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRL
def trieRRLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9482770506747171700928) (leaf 9482770506747171569856)) (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392))) (.fork (.fork (leaf 9482761497348356702400) (leaf 3162371)) (.fork (leaf 3187075) (leaf 3195139)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3318163) (.fork (leaf 3326211) (leaf 3350935))))))
def RootsRRLRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRL
def trieRRLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391749) (leaf 3416479)) (.fork (leaf 3424517) (leaf 3449251))) (.fork (.fork (leaf 3457285) (leaf 3482023)) (.fork (leaf 3490053) (leaf 3514795)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3211529))) (.fork (.fork (leaf 3227913) (leaf 3260681)) (.fork (leaf 3293449) (.fork (leaf 3178765) (leaf 3195149))))))
def RootsRRLRRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRRR
def trieRRLRRR : Replay.Store := .fork trieRRLRRRL trieRRLRRRR
def RootsRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRRR
def trieRRLRR : Replay.Store := .fork trieRRLRRL trieRRLRRR
def RootsRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLRR
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def RootsRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRLR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def RootsRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRL
def trieRRRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244301) (leaf 3162383)) (.fork (leaf 3211535) (leaf 3244303))) (.fork (.fork (leaf 3260687) (leaf 3293455)) (.fork (leaf 3326223) (leaf 3408145)))) (.fork (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3522833) (leaf 3358995))) (.fork (.fork (leaf 3391763) (leaf 3424531)) (.fork (leaf 3490067) (leaf 3522835)))))
def trieRRRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178773) (leaf 3195157)) (.fork (leaf 3277077) (leaf 3162391))) (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3326231)))) (.fork (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3473689))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3195163) (.fork (leaf 3244315) (leaf 3277083))))))
def RootsRRRLLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLLR
def trieRRRLLL : Replay.Store := .fork trieRRRLLLL trieRRRLLLR
def RootsRRRLLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLL
def trieRRRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3473693))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3408159)))) (.fork (.fork (.fork (leaf 3440927) (leaf 3178785)) (.fork (leaf 3359011) (leaf 3391779))) (.fork (.fork (leaf 3424547) (leaf 3457315)) (.fork (leaf 3178789) (leaf 3195173)))))
def trieRRRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309861) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3309863))) (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3522857) (leaf 3162411))) (.fork (.fork (leaf 3195179) (leaf 3244331)) (.fork (leaf 3260715) (.fork (leaf 3309867) (leaf 3326251))))))
def RootsRRRLLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLRR
def trieRRRLLR : Replay.Store := .fork trieRRRLLRL trieRRRLLRR
def RootsRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLLR
def trieRRRLL : Replay.Store := .fork trieRRRLLL trieRRRLLR
def RootsRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLL
def trieRRRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325))) (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3178801) (leaf 3309873)))) (.fork (.fork (.fork (leaf 3326257) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359031)))))
def trieRRRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408183) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3506487))) (.fork (.fork (leaf 3522871) (leaf 3178809)) (.fork (leaf 3227961) (leaf 3277113)))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))) (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3178813) (.fork (leaf 3195197) (leaf 3244349))))))
def RootsRRRLRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRLR
def trieRRRLRL : Replay.Store := .fork trieRRRLRLL trieRRRLRLR
def RootsRRRLRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRL
def trieRRRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277117) (leaf 3211583)) (.fork (leaf 3277119) (leaf 3309887))) (.fork (.fork (leaf 3326271) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193)))) (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3359043)) (.fork (leaf 3391811) (leaf 3539267)))))
def trieRRRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3178821) (leaf 3227973)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (.fork (leaf 3375433) (leaf 3408201)) (.fork (leaf 3424585) (leaf 3457353))) (.fork (.fork (leaf 3490121) (leaf 3539273)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))))))
def RootsRRRLRRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRRR
def trieRRRLRR : Replay.Store := .fork trieRRRLRRL trieRRRLRRR
def RootsRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLRR
def trieRRRLR : Replay.Store := .fork trieRRRLRL trieRRRLRR
def RootsRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRLR
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def RootsRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRL
def trieRRRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3375437) (leaf 3391821))) (.fork (.fork (leaf 3440973) (leaf 3457357)) (.fork (leaf 3539277) (leaf 3178833)))) (.fork (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3293521) (leaf 3342673))) (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749)))))
def trieRRRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3408215))) (.fork (.fork (leaf 3424599) (leaf 3473751)) (.fork (leaf 3490135) (leaf 3539287)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3211609)) (.fork (leaf 3359067) (leaf 3391835))) (.fork (.fork (leaf 3440987) (leaf 3473755)) (.fork (leaf 3490139) (.fork (leaf 3539291) (leaf 3178845))))))
def RootsRRRRLLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLLR
def trieRRRRLL : Replay.Store := .fork trieRRRRLLL trieRRRRLLR
def RootsRRRRLL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLL
def trieRRRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195229) (leaf 3342685)) (.fork (leaf 3162463) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3293535) (leaf 3318163)))) (.fork (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3539297)))))
def trieRRRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195235) (leaf 3309923)) (.fork (leaf 3375461) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3506533) (leaf 3539301)))) (.fork (.fork (.fork (leaf 3359079) (leaf 3408231)) (.fork (leaf 3457383) (leaf 3506535))) (.fork (.fork (leaf 3178857) (leaf 3359083)) (.fork (leaf 3441003) (.fork (leaf 3506539) (leaf 3178861))))))
def RootsRRRRLRR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLRR
def trieRRRRLR : Replay.Store := .fork trieRRRRLRL trieRRRRLRR
def RootsRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRLR
def trieRRRRL : Replay.Store := .fork trieRRRRLL trieRRRRLR
def RootsRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRL
def trieRRRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195245) (leaf 3162479)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3260783) (leaf 3285391)) (.fork (leaf 3309935) (leaf 3342703)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313))) (.fork (.fork (leaf 3359091) (leaf 3391859)) (.fork (leaf 3424627) (leaf 3506547)))))
def trieRRRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539315) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))))))
def RootsRRRRRLR (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRLR
def trieRRRRRL : Replay.Store := .fork trieRRRRRLL trieRRRRRLR
def RootsRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRL
def trieRRRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))) (.fork (.fork (leaf 3441023) (leaf 3539327)) (.fork (leaf 3178881) (leaf 3309953)))) (.fork (.fork (.fork (leaf 3342721) (leaf 7)) (.fork (leaf 135) (leaf 11))) (.fork (.fork (leaf 139) (leaf 1245208)) (.fork (leaf 1277980) (.fork (leaf 1376296) (leaf 1409068))))))
def RootsRRRRRRL (f : Nat → Bool) : Prop := Replay.Claims f trieRRRRRRL
def trieRRRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47) (leaf 175)) (.fork (leaf 1474612) (leaf 1490998))) (.fork (.fork (leaf 1523770) (leaf 1572928)) (.fork (leaf 1638472) (leaf 1671244)))) (.fork (.fork (.fork (leaf 79) (leaf 207)) (.fork (leaf 1736788) (leaf 1753174))) (.fork (.fork (leaf 1785946) (leaf 1835104)) (.fork (leaf 1867876) (.fork (leaf 2031736) (leaf 2064508))))))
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
end Cert033455
namespace Cert033455
open Q7.Orbit033455
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 54, 6, 56]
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
end Cert033455
namespace Q7.Orbit033455
open Cert033455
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
end Q7.Orbit033455
namespace Q7.Orbit033455
open Cert033455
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
end Q7.Orbit033455
namespace Q7.Orbit033455
open Cert033455
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 54 6 56 = [0, 3, 3, 4, 5, 5] := by decide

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
end Q7.Orbit033455
namespace Cert033455
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLL {f : Assignment} (m : Model f) : RootsLLLLLL f :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩, ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)), (m.upC 0 1 [1, 16] (by decide))⟩, ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 5, 33] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.upC 1 0 [0, 17, 33] (by decide))⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 5] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 33] (by decide)), ⟨(m.upC 1 1 [0, 5, 9] (by decide)), (m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLLR {f : Assignment} (m : Model f) : RootsLLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [9, 17, 33] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [1, 7, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)), (m.upC 3 0 [1, 7, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [7, 11, 35] (by decide)), (m.upC 3 0 [7, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩, ⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨⟨(m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : RootsLLLLL f :=
  ⟨linkRootsLLLLLL m, linkRootsLLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRL {f : Assignment} (m : Model f) : RootsLLLLRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.sepC 5 (by decide)), (m.upC 5 0 [7, 1, 13] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)), (m.upC 5 0 [7, 1, 37] (by decide))⟩, ⟨(m.upC 5 0 [7, 13, 21] (by decide)), (m.upC 5 0 [7, 13, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)), (m.upC 5 0 [1, 13, 21] (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), (m.upC 5 1 [7, 1, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)), (m.upC 5 1 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [13, 21, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.pinC 6 0 (by decide)), (m.pinC 6 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLLRR {f : Assignment} (m : Model f) : RootsLLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 6 0 [7, 14] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 14] (by decide)), (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩, ⟨⟨(m.sepC 7 (by decide)), (m.upC 7 0 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 0 [6, 5, 15] (by decide)), (m.upC 7 0 [6, 5, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 0 [6, 5, 39] (by decide)), (m.upC 7 0 [6, 3, 15] (by decide))⟩, ⟨(m.upC 7 0 [6, 3, 23] (by decide)), (m.upC 7 0 [6, 3, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 0 [6, 15, 23] (by decide)), (m.upC 7 0 [6, 15, 39] (by decide))⟩, ⟨(m.upC 7 0 [6, 23, 39] (by decide)), (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 15] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 23] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩, ⟨⟨(m.upC 7 1 [6, 3, 15] (by decide)), (m.upC 7 1 [6, 3, 23] (by decide))⟩, ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 15, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩, ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩, ⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [9, 0, 40] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [9, 0, 24] (by decide)), (m.upC 8 1 [9, 0, 40] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [10, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [10, 0, 40] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩, ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [8, 11, 13] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)), (m.upC 9 0 [8, 11, 41] (by decide))⟩, ⟨(m.upC 9 0 [8, 13, 25] (by decide)), (m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), (m.upC 9 0 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)), (m.upC 9 0 [13, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 11, 13] (by decide)), ⟨(m.upC 9 1 [8, 11, 25] (by decide)), (m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRLR {f : Assignment} (m : Model f) : RootsLLLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)), (m.upC 9 1 [8, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [8, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 1] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 1, 25] (by decide))⟩, ⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)), (m.upC 10 0 [11, 8, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 8, 42] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [8, 14, 42] (by decide)), (m.upC 10 0 [8, 26, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)), ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : RootsLLLRL f :=
  ⟨linkRootsLLLRLL m, linkRootsLLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRL {f : Assignment} (m : Model f) : RootsLLLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)), (m.upC 10 1 [11, 8, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [8, 14, 26] (by decide))⟩, ⟨(m.upC 10 1 [8, 14, 42] (by decide)), (m.upC 10 1 [8, 26, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [10, 9, 27] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩, ⟨(m.upC 11 0 [10, 15, 3] (by decide)), (m.upC 11 0 [10, 15, 27] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)), (m.upC 11 0 [10, 3, 27] (by decide))⟩, ⟨(m.upC 11 0 [10, 3, 43] (by decide)), (m.upC 11 0 [9, 15, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)), (m.upC 11 0 [9, 15, 43] (by decide))⟩, ⟨(m.upC 11 0 [9, 3, 27] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 0 [9, 27, 43] (by decide)), (m.upC 11 0 [15, 3, 27] (by decide))⟩, ⟨(m.upC 11 0 [15, 3, 43] (by decide)), ⟨(m.upC 11 0 [15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLLRRR {f : Assignment} (m : Model f) : RootsLLLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 15] (by decide))⟩, ⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 15, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 3, 27] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)), (m.upC 11 1 [9, 15, 3] (by decide))⟩, ⟨(m.upC 11 1 [9, 15, 27] (by decide)), ⟨(m.upC 11 1 [9, 15, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩, ⟨(m.upC 11 1 [15, 27, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.sepC 12 (by decide))⟩, ⟨(m.upC 12 0 [13, 14, 8] (by decide)), (m.upC 12 0 [13, 14, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)), (m.upC 12 0 [13, 8, 28] (by decide))⟩, ⟨(m.upC 12 0 [13, 8, 44] (by decide)), ⟨(m.upC 12 0 [13, 28, 44] (by decide)), (m.upC 12 0 [14, 8, 44] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)), (m.upC 12 0 [8, 28, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩, ⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14, 8] (by decide))⟩, ⟨(m.upC 12 1 [13, 14, 28] (by decide)), (m.upC 12 1 [13, 14, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 8, 28] (by decide)), (m.upC 12 1 [13, 8, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 28, 44] (by decide)), (m.upC 12 1 [14, 8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)), (m.upC 12 1 [14, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [8, 28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)), (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)), (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩, ⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 15, 9] (by decide))⟩, ⟨(m.upC 13 0 [12, 15, 5] (by decide)), (m.upC 13 0 [12, 15, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 13 0 [12, 15, 45] (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), (m.upC 13 0 [12, 5, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)), (m.upC 13 0 [12, 29, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 9, 5] (by decide)), ⟨(m.upC 13 0 [15, 9, 29] (by decide)), (m.upC 13 0 [15, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLLR {f : Assignment} (m : Model f) : RootsLLRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [15, 5, 29] (by decide)), (m.upC 13 0 [15, 5, 45] (by decide))⟩, ⟨(m.upC 13 0 [15, 29, 45] (by decide)), (m.upC 13 0 [9, 5, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)), (m.upC 13 0 [9, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩, ⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 15, 9] (by decide)), (m.upC 13 1 [12, 15, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.upC 13 1 [15, 9, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)), (m.upC 13 1 [9, 5, 45] (by decide))⟩, ⟨(m.upC 13 1 [9, 29, 45] (by decide)), (m.upC 13 1 [5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)), (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))⟩, ⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)), (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 12, 6] (by decide)), (m.upC 14 0 [15, 10, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : RootsLLRLL f :=
  ⟨linkRootsLLRLLL m, linkRootsLLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRL {f : Assignment} (m : Model f) : RootsLLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 14 0 [15, 6, 30] (by decide)), (m.upC 14 0 [15, 6, 46] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.upC 14 0 [10, 6, 30] (by decide))⟩, ⟨(m.upC 14 0 [10, 6, 46] (by decide)), (m.upC 14 0 [6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)), (m.upC 14 1 [15, 12, 6] (by decide))⟩, ⟨(m.upC 14 1 [15, 10, 6] (by decide)), (m.upC 14 1 [15, 6, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [15, 6, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 14 1 [10, 6, 30] (by decide)), (m.upC 14 1 [10, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [6, 30, 46] (by decide)), (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩, ⟨⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 13, 11] (by decide))⟩, ⟨(m.upC 15 0 [14, 13, 31] (by decide)), (m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [14, 11, 47] (by decide))⟩, ⟨(m.upC 15 0 [14, 31, 47] (by decide)), (m.upC 15 0 [13, 11, 7] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 47] (by decide))⟩, ⟨(m.upC 15 0 [13, 7, 31] (by decide)), ⟨(m.upC 15 0 [13, 7, 47] (by decide)), (m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRLRR {f : Assignment} (m : Model f) : RootsLLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)), (m.upC 15 0 [11, 7, 47] (by decide))⟩, ⟨(m.upC 15 0 [11, 31, 47] (by decide)), (m.upC 15 0 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 0 [14, 13, 11, 7, 31] (by decide)), (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))⟩, ⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)), (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)), (m.upC 15 1 [14, 13, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 13, 47] (by decide)), (m.upC 15 1 [14, 11, 31] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 11, 7] (by decide)), (m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 18, 0] (by decide)), (m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 20, 0] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩, ⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)), (m.upC 16 1 [17, 18, 0] (by decide))⟩, ⟨(m.upC 16 1 [17, 20, 0] (by decide)), ⟨(m.upC 16 1 [17, 24, 0] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)), (m.upC 16 1 [18, 24, 0] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 24, 0] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩, ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)), (m.upC 17 0 [16, 19, 49] (by decide))⟩, ⟨(m.upC 17 0 [16, 21, 25] (by decide)), (m.upC 17 0 [16, 21, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [25, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 17 1 [16, 19, 21] (by decide))⟩, ⟨(m.upC 17 1 [16, 19, 25] (by decide)), (m.upC 17 1 [16, 19, 49] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)), (m.upC 17 1 [16, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [16, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRLR {f : Assignment} (m : Model f) : RootsLLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [25, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩, ⟨⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 16, 26] (by decide))⟩, ⟨(m.upC 18 0 [19, 16, 50] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 16, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [16, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 17, 51] (by decide)), ⟨(m.upC 19 0 [18, 23, 27] (by decide)), (m.upC 19 0 [18, 23, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : RootsLLRRL f :=
  ⟨linkRootsLLRRLL m, linkRootsLLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRL {f : Assignment} (m : Model f) : RootsLLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 19 0 [18, 23, 51] (by decide)), (m.upC 19 0 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 0 [18, 3, 51] (by decide)), (m.upC 19 0 [17, 23, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.upC 19 0 [17, 27, 3] (by decide))⟩, ⟨(m.upC 19 0 [17, 27, 51] (by decide)), (m.upC 19 0 [17, 3, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [23, 27, 3] (by decide)), (m.upC 19 0 [23, 27, 51] (by decide))⟩, ⟨(m.upC 19 0 [23, 3, 51] (by decide)), (m.upC 19 0 [27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 23] (by decide)), (m.upC 19 1 [18, 17, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.upC 19 1 [18, 23, 27] (by decide)), (m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 3, 51] (by decide)), (m.upC 19 1 [17, 23, 27] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)), (m.upC 19 1 [17, 23, 51] (by decide))⟩, ⟨(m.upC 19 1 [17, 27, 3] (by decide)), ⟨(m.upC 19 1 [17, 3, 51] (by decide)), (m.upC 19 1 [23, 27, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLLRRRR {f : Assignment} (m : Model f) : RootsLLRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [23, 3, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 20 (by decide)), (m.upC 20 0 [21, 16, 28] (by decide))⟩, ⟨(m.upC 20 0 [21, 16, 52] (by decide)), (m.upC 20 0 [21, 28, 52] (by decide))⟩⟩, ⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)), (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩, ⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)), ⟨(m.lowC 20 0 [21, 22, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)), (m.upC 20 1 [21, 16, 52] (by decide))⟩, ⟨(m.upC 20 1 [21, 28, 52] (by decide)), (m.upC 20 1 [16, 28, 52] (by decide))⟩⟩, ⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)), (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 21 (by decide)), (m.upC 21 0 [20, 23, 17] (by decide))⟩, ⟨(m.upC 21 0 [20, 23, 29] (by decide)), (m.upC 21 0 [20, 23, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.upC 21 0 [20, 5, 53] (by decide)), (m.upC 21 0 [23, 17, 5] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)), (m.upC 21 0 [23, 29, 53] (by decide))⟩, ⟨(m.upC 21 0 [23, 5, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.upC 21 0 [17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)), (m.upC 21 1 [20, 23, 29] (by decide))⟩, ⟨(m.upC 21 1 [20, 23, 5] (by decide)), (m.upC 21 1 [20, 23, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)), (m.upC 21 1 [20, 17, 5] (by decide))⟩, ⟨(m.upC 21 1 [20, 17, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)), (m.upC 21 1 [20, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [23, 17, 5] (by decide)), (m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLLR {f : Assignment} (m : Model f) : RootsLRLLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)), (m.upC 23 0 [21, 19, 55] (by decide))⟩, ⟨(m.upC 23 0 [21, 31, 7] (by decide)), (m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 0 [19, 31, 7] (by decide)), (m.upC 23 0 [19, 31, 55] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))⟩⟩, ⟨⟨(m.lowC 23 0 [22, 19, 31, 7, 55] (by decide)), (m.upC 23 1 [21, 19, 31] (by decide))⟩, ⟨(m.upC 23 1 [21, 19, 7] (by decide)), (m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [21, 7, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [19, 7, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)), (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩, ⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)), (m.sepC 24 (by decide))⟩⟩, ⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)), (m.upC 24 0 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 0 [25, 16, 56] (by decide)), ⟨(m.upC 24 0 [25, 8, 56] (by decide)), (m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : RootsLRLLL f :=
  ⟨linkRootsLRLLLL m, linkRootsLRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRL {f : Assignment} (m : Model f) : RootsLRLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [26, 16, 56] (by decide)), (m.upC 24 0 [26, 8, 56] (by decide))⟩, ⟨(m.upC 24 0 [28, 16, 56] (by decide)), (m.upC 24 0 [28, 8, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)), (m.upC 24 1 [25, 28, 56] (by decide))⟩, ⟨(m.upC 24 1 [25, 16, 56] (by decide)), (m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)), (m.upC 24 1 [26, 16, 56] (by decide))⟩, ⟨(m.upC 24 1 [26, 8, 56] (by decide)), (m.upC 24 1 [28, 16, 56] (by decide))⟩⟩, ⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)), (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))⟩, ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [24, 27, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 25 0 [24, 27, 9] (by decide)), (m.upC 25 0 [24, 29, 17] (by decide))⟩, ⟨(m.upC 25 0 [24, 29, 9] (by decide)), (m.upC 25 0 [24, 17, 9] (by decide))⟩⟩, ⟨⟨(m.upC 25 0 [27, 29, 17] (by decide)), (m.upC 25 0 [27, 29, 9] (by decide))⟩, ⟨(m.upC 25 0 [27, 17, 9] (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 27, 29] (by decide)), ⟨(m.upC 25 1 [24, 27, 17] (by decide)), (m.upC 25 1 [24, 27, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLLRR {f : Assignment} (m : Model f) : RootsLRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)), (m.upC 25 1 [24, 29, 9] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.upC 25 1 [27, 29, 17] (by decide))⟩⟩, ⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)), (m.upC 25 1 [27, 17, 9] (by decide))⟩, ⟨(m.upC 25 1 [27, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 25 1 [29, 9, 57] (by decide)), (m.upC 25 1 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 26 (by decide)), (m.upC 26 0 [27, 24, 10] (by decide))⟩, ⟨(m.upC 26 0 [27, 30, 10] (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [27, 24, 10] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [27, 30, 18] (by decide)), (m.upC 26 1 [27, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [27, 30, 58] (by decide)), ⟨(m.upC 26 1 [27, 18, 10] (by decide)), (m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 26 1 [24, 30, 10] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 1 [30, 18, 10] (by decide)), (m.upC 26 1 [30, 18, 58] (by decide))⟩⟩, ⟨⟨(m.upC 26 1 [30, 10, 58] (by decide)), (m.upC 26 1 [18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨⟨(m.sepC 27 (by decide)), (m.upC 27 0 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 19] (by decide)), (m.upC 27 0 [26, 25, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [26, 25, 59] (by decide)), (m.upC 27 0 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [26, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)), (m.upC 27 0 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 0 [26, 11, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 0 [25, 19, 11] (by decide)), (m.upC 27 0 [25, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRLR {f : Assignment} (m : Model f) : RootsLRLRLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide)), (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))⟩, ⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)), (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 27 0 [25, 31, 19, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 25, 19] (by decide)), (m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)), (m.upC 27 1 [26, 19, 59] (by decide))⟩, ⟨(m.upC 27 1 [26, 11, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 19, 11] (by decide)), (m.upC 27 1 [25, 19, 59] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩, ⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)), (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))⟩, ⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 30, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : RootsLRLRL f :=
  ⟨linkRootsLRLRLL m, linkRootsLRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRL {f : Assignment} (m : Model f) : RootsLRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 28 0 [29, 24, 12] (by decide)), (m.upC 28 0 [30, 24, 20] (by decide))⟩, ⟨(m.upC 28 0 [30, 24, 12] (by decide)), (m.upC 28 0 [30, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 0 [30, 12, 60] (by decide)), (m.upC 28 0 [24, 20, 12] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩, ⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)), (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)), (m.upC 28 1 [29, 30, 24] (by decide))⟩, ⟨(m.upC 28 1 [29, 30, 20] (by decide)), (m.upC 28 1 [29, 30, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [29, 30, 60] (by decide)), (m.upC 28 1 [29, 20, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 24, 20] (by decide)), (m.upC 28 1 [30, 20, 12] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 20, 60] (by decide)), (m.upC 28 1 [24, 20, 12] (by decide))⟩, ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)), (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩, ⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)), (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩, ⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩, ⟨(m.upC 29 0 [28, 31, 25] (by decide)), ⟨(m.upC 29 0 [28, 31, 21] (by decide)), (m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRLRRR {f : Assignment} (m : Model f) : RootsLRLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)), (m.upC 29 0 [28, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [28, 25, 13] (by decide)), (m.upC 29 0 [28, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)), (m.upC 29 0 [28, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [28, 13, 61] (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)), (m.upC 29 0 [25, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [25, 21, 61] (by decide)), ⟨(m.upC 29 0 [25, 13, 61] (by decide)), (m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)), (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))⟩, ⟨(m.lowC 29 0 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 31, 25] (by decide)), (m.upC 29 1 [28, 31, 21] (by decide))⟩, ⟨(m.upC 29 1 [28, 31, 13] (by decide)), (m.upC 29 1 [28, 31, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)), (m.upC 29 1 [28, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [28, 25, 61] (by decide)), (m.upC 29 1 [28, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)), (m.upC 29 1 [28, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.upC 29 1 [25, 21, 13] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)), (m.upC 29 1 [25, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [21, 13, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)), (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩, ⟨⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 28, 26] (by decide)), (m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [28, 26, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)), (m.upC 30 0 [28, 14, 62] (by decide))⟩, ⟨(m.upC 30 0 [26, 14, 62] (by decide)), (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 28, 26] (by decide)), (m.upC 30 1 [31, 28, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLLR {f : Assignment} (m : Model f) : RootsLRRLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)), (m.upC 30 1 [28, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [26, 14, 62] (by decide)), (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)), (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 31 (by decide)), (m.upC 31 0 [30, 29, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 29, 15] (by decide)), (m.upC 31 0 [30, 29, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 27, 15] (by decide)), (m.upC 31 0 [30, 27, 63] (by decide))⟩, ⟨(m.upC 31 0 [30, 23, 15] (by decide)), (m.upC 31 0 [30, 23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 15, 63] (by decide)), (m.upC 31 0 [29, 27, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 27, 63] (by decide)), (m.upC 31 0 [29, 23, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [29, 23, 63] (by decide)), (m.upC 31 0 [29, 15, 63] (by decide))⟩, ⟨(m.upC 31 0 [27, 23, 15] (by decide)), (m.upC 31 0 [27, 23, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [27, 15, 63] (by decide)), (m.upC 31 0 [23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩, ⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)), (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)), ⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : RootsLRRLL f :=
  ⟨linkRootsLRRLLL m, linkRootsLRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRL {f : Assignment} (m : Model f) : RootsLRRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 29, 63] (by decide)), (m.upC 31 1 [30, 27, 23] (by decide))⟩, ⟨(m.upC 31 1 [30, 27, 15] (by decide)), (m.upC 31 1 [30, 27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 23, 15] (by decide)), (m.upC 31 1 [30, 23, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 15, 63] (by decide)), (m.upC 31 1 [29, 27, 23] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)), (m.upC 31 1 [29, 23, 15] (by decide))⟩, ⟨(m.upC 31 1 [29, 23, 63] (by decide)), (m.upC 31 1 [29, 15, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [27, 23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)), (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩, ⟨⟨(m.upC 32 0 [33, 34, 0] (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 36, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))⟩, ⟨(m.upC 32 1 [33, 34, 0] (by decide)), (m.upC 32 1 [33, 36, 0] (by decide))⟩⟩, ⟨⟨(m.upC 32 1 [33, 40, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 36, 0] (by decide)), ⟨(m.upC 32 1 [34, 40, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRLRR {f : Assignment} (m : Model f) : RootsLRRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 32 1 [36, 40, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩, ⟨(m.lowC 32 1 [33, 34, 36, 40, 48] (by decide)), (m.sepC 33 (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [32, 35, 37] (by decide)), (m.upC 33 0 [32, 35, 41] (by decide))⟩, ⟨(m.upC 33 0 [32, 35, 49] (by decide)), (m.upC 33 0 [32, 37, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 0 [32, 37, 49] (by decide)), (m.upC 33 0 [32, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [35, 41, 49] (by decide))⟩, ⟨(m.upC 33 0 [35, 41, 1] (by decide)), (m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 49, 1] (by decide)), (m.upC 33 0 [41, 49, 1] (by decide))⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))⟩, ⟨(m.upC 33 1 [32, 35, 37] (by decide)), (m.upC 33 1 [32, 35, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 33 1 [32, 35, 49] (by decide)), (m.upC 33 1 [32, 37, 41] (by decide))⟩, ⟨(m.upC 33 1 [32, 37, 49] (by decide)), (m.upC 33 1 [32, 41, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [35, 37, 41] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 1] (by decide)), ⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)), (m.upC 33 1 [37, 41, 49] (by decide))⟩, ⟨(m.upC 33 1 [37, 41, 1] (by decide)), (m.upC 33 1 [37, 49, 1] (by decide))⟩⟩, ⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 32, 42] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 32, 50] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [32, 42, 50] (by decide)), (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 32, 42] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [35, 32, 50] (by decide)), (m.upC 34 1 [35, 42, 50] (by decide))⟩, ⟨(m.upC 34 1 [32, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 51] (by decide))⟩, ⟨(m.upC 35 0 [34, 33, 3] (by decide)), ⟨(m.upC 35 0 [34, 39, 43] (by decide)), (m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRLR {f : Assignment} (m : Model f) : RootsLRRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 51] (by decide)), (m.upC 35 0 [33, 39, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [39, 43, 51] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 0 [43, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)), (m.upC 35 1 [34, 33, 51] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 3] (by decide)), (m.upC 35 1 [34, 39, 43] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)), (m.upC 35 1 [34, 39, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 51, 3] (by decide)), (m.upC 35 1 [33, 39, 43] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [33, 39, 51] (by decide)), (m.upC 35 1 [33, 39, 3] (by decide))⟩, ⟨(m.upC 35 1 [33, 43, 51] (by decide)), (m.upC 35 1 [33, 43, 3] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 51, 3] (by decide)), (m.upC 35 1 [39, 43, 51] (by decide))⟩, ⟨(m.upC 35 1 [39, 43, 3] (by decide)), ⟨(m.upC 35 1 [39, 51, 3] (by decide)), (m.upC 35 1 [43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : RootsLRRRL f :=
  ⟨linkRootsLRRRLL m, linkRootsLRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRL {f : Assignment} (m : Model f) : RootsLRRRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.sepC 36 (by decide)), (m.upC 36 0 [37, 32, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 36 0 [37, 32, 52] (by decide)), (m.upC 36 0 [37, 44, 52] (by decide))⟩, ⟨(m.lowC 36 0 [37, 38, 32, 44, 4] (by decide)), (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.upC 36 1 [37, 32, 44] (by decide))⟩, ⟨(m.upC 36 1 [37, 32, 52] (by decide)), (m.upC 36 1 [37, 44, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 36 1 [32, 44, 52] (by decide)), (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 38, 32, 52, 4] (by decide)), (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))⟩⟩, ⟨⟨(m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩, ⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [36, 39, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), (m.upC 37 0 [36, 45, 5] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [36, 53, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 53] (by decide)), (m.upC 37 0 [39, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsLRRRRR {f : Assignment} (m : Model f) : RootsLRRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [33, 45, 53] (by decide)), (m.upC 37 0 [33, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.upC 37 0 [45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 39, 33] (by decide)), (m.upC 37 1 [36, 39, 45] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)), (m.upC 37 1 [36, 39, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 33, 45] (by decide)), ⟨(m.upC 37 1 [36, 33, 53] (by decide)), (m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 53, 5] (by decide))⟩, ⟨(m.upC 37 1 [39, 33, 45] (by decide)), (m.upC 37 1 [39, 33, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [39, 33, 5] (by decide)), (m.upC 37 1 [39, 45, 53] (by decide))⟩, ⟨(m.upC 37 1 [39, 45, 5] (by decide)), (m.upC 37 1 [39, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [33, 45, 53] (by decide)), (m.upC 37 1 [33, 45, 5] (by decide))⟩, ⟨(m.upC 37 1 [33, 53, 5] (by decide)), (m.upC 37 1 [45, 53, 5] (by decide))⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [37, 35, 47] (by decide)), (m.upC 39 0 [37, 35, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 0 [37, 35, 7] (by decide)), (m.upC 39 0 [37, 47, 55] (by decide))⟩, ⟨(m.upC 39 0 [37, 47, 7] (by decide)), (m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 39 0 [35, 47, 7] (by decide)), (m.upC 39 0 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [37, 35, 47] (by decide))⟩, ⟨(m.upC 39 1 [37, 35, 55] (by decide)), (m.upC 39 1 [37, 35, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)), (m.upC 39 1 [37, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [37, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)), (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))⟩, ⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)), (m.sepC 40 (by decide))⟩⟩, ⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)), (m.upC 40 0 [41, 44, 56] (by decide))⟩, ⟨(m.upC 40 0 [41, 32, 56] (by decide)), ⟨(m.upC 40 0 [41, 56, 8] (by decide)), (m.upC 40 0 [42, 44, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLLR {f : Assignment} (m : Model f) : RootsRLLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [42, 32, 56] (by decide)), (m.upC 40 0 [42, 56, 8] (by decide))⟩, ⟨(m.upC 40 0 [44, 32, 56] (by decide)), (m.upC 40 0 [44, 56, 8] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)), (m.upC 40 1 [41, 44, 56] (by decide))⟩, ⟨(m.upC 40 1 [41, 32, 56] (by decide)), (m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)), (m.upC 40 1 [42, 32, 56] (by decide))⟩, ⟨(m.upC 40 1 [42, 56, 8] (by decide)), (m.upC 40 1 [44, 32, 56] (by decide))⟩⟩, ⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)), (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩, ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 43, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 0 [40, 43, 9] (by decide)), (m.upC 41 0 [40, 45, 33] (by decide))⟩, ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 9] (by decide))⟩⟩, ⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)), (m.upC 41 0 [43, 33, 9] (by decide))⟩, ⟨(m.upC 41 0 [45, 33, 57] (by decide)), (m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 43, 45] (by decide)), ⟨(m.upC 41 1 [40, 43, 33] (by decide)), (m.upC 41 1 [40, 43, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : RootsRLLLL f :=
  ⟨linkRootsRLLLLL m, linkRootsRLLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRL {f : Assignment} (m : Model f) : RootsRLLLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 33, 9] (by decide)), (m.upC 41 1 [43, 45, 33] (by decide))⟩⟩, ⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [43, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [43, 57, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.upC 41 1 [33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 42 (by decide)), (m.upC 42 0 [43, 46, 10] (by decide))⟩, ⟨(m.upC 42 0 [43, 34, 10] (by decide)), (m.upC 42 0 [43, 58, 10] (by decide))⟩⟩, ⟨⟨(m.upC 42 0 [40, 34, 10] (by decide)), (m.upC 42 0 [46, 34, 10] (by decide))⟩, ⟨(m.upC 42 0 [46, 58, 10] (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 40, 46] (by decide)), ⟨(m.upC 42 1 [43, 40, 34] (by decide)), (m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLLRR {f : Assignment} (m : Model f) : RootsRLLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 46, 58] (by decide)), (m.upC 42 1 [43, 46, 10] (by decide))⟩, ⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [40, 46, 34] (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.upC 42 1 [40, 34, 10] (by decide))⟩, ⟨(m.upC 42 1 [46, 34, 58] (by decide)), (m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [46, 58, 10] (by decide)), (m.upC 42 1 [34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 41, 47] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)), (m.upC 43 0 [42, 47, 35] (by decide))⟩, ⟨(m.upC 43 0 [42, 47, 59] (by decide)), (m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 47, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)), (m.upC 43 0 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 35, 59] (by decide)), ⟨(m.upC 43 0 [41, 35, 11] (by decide)), (m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)), (m.upC 43 0 [47, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [47, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩, ⟨(m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 35] (by decide)), (m.upC 43 1 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 59] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 35] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)), (m.upC 43 1 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 43 1 [47, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [35, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩, ⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩, ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)), (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRLR {f : Assignment} (m : Model f) : RootsRLLRLR f :=
  ⟨⟨⟨⟨⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 46, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 40, 36] (by decide)), (m.upC 44 0 [46, 36, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 36, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 36, 12] (by decide)), (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩, ⟨(m.lowC 44 0 [45, 46, 36, 60, 12] (by decide)), (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 0 [46, 40, 36, 60, 12] (by decide)), (m.upC 44 1 [45, 46, 40] (by decide))⟩, ⟨(m.upC 44 1 [45, 46, 36] (by decide)), (m.upC 44 1 [45, 46, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [45, 46, 12] (by decide)), (m.upC 44 1 [45, 40, 36] (by decide))⟩, ⟨(m.upC 44 1 [45, 40, 12] (by decide)), (m.upC 44 1 [45, 36, 60] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 40, 36] (by decide)), (m.upC 44 1 [46, 40, 12] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)), (m.upC 44 1 [46, 36, 12] (by decide))⟩, ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 36, 12] (by decide))⟩⟩, ⟨⟨(m.lowC 44 1 [45, 46, 40, 36, 60] (by decide)), (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))⟩, ⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)), ⟨(m.lowC 44 1 [45, 46, 36, 60, 12] (by decide)), (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : RootsRLLRL f :=
  ⟨linkRootsRLLRLL m, linkRootsRLLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRL {f : Assignment} (m : Model f) : RootsRLLRRL f :=
  ⟨⟨⟨⟨⟨(m.lowC 44 1 [46, 40, 36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [44, 47, 41] (by decide)), (m.upC 45 0 [44, 47, 37] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)), (m.upC 45 0 [44, 47, 13] (by decide))⟩, ⟨(m.upC 45 0 [44, 41, 37] (by decide)), (m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)), (m.upC 45 0 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [44, 37, 13] (by decide)), (m.upC 45 0 [44, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [47, 41, 37] (by decide)), (m.upC 45 0 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 0 [47, 41, 13] (by decide)), (m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)), (m.upC 45 0 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [47, 41, 37, 61, 13] (by decide)), (m.upC 45 1 [44, 47, 41] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [44, 47, 37] (by decide)), (m.upC 45 1 [44, 47, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 47, 13] (by decide)), ⟨(m.upC 45 1 [44, 41, 37] (by decide)), (m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLLRRR {f : Assignment} (m : Model f) : RootsRLLRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)), (m.upC 45 1 [44, 37, 61] (by decide))⟩, ⟨(m.upC 45 1 [44, 37, 13] (by decide)), (m.upC 45 1 [44, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [41, 37, 61] (by decide)), (m.upC 45 1 [41, 37, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.upC 45 1 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)), ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)), (m.upC 46 0 [47, 44, 62] (by decide))⟩, ⟨(m.upC 46 0 [47, 44, 14] (by decide)), (m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)), (m.upC 46 0 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 0 [44, 42, 62] (by decide)), (m.upC 46 0 [44, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)), (m.upC 46 1 [47, 44, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [44, 42, 62] (by decide))⟩, ⟨(m.upC 46 1 [44, 42, 14] (by decide)), (m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩, ⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)), (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩, ⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)), (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩, ⟨(m.sepC 47 (by decide)), (m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 0 [46, 45, 63] (by decide)), (m.upC 47 0 [46, 45, 15] (by decide))⟩, ⟨(m.upC 47 0 [46, 43, 63] (by decide)), (m.upC 47 0 [46, 43, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [46, 39, 63] (by decide)), (m.upC 47 0 [46, 39, 15] (by decide))⟩, ⟨(m.upC 47 0 [46, 63, 15] (by decide)), (m.upC 47 0 [45, 43, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)), (m.upC 47 0 [45, 39, 63] (by decide))⟩, ⟨(m.upC 47 0 [45, 39, 15] (by decide)), (m.upC 47 0 [45, 63, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 0 [43, 39, 63] (by decide)), (m.upC 47 0 [43, 39, 15] (by decide))⟩, ⟨(m.upC 47 0 [43, 63, 15] (by decide)), ⟨(m.upC 47 0 [39, 63, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLLR {f : Assignment} (m : Model f) : RootsRLRLLR f :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩, ⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.upC 47 1 [46, 45, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 47 1 [46, 45, 15] (by decide)), (m.upC 47 1 [46, 43, 39] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 63] (by decide)), (m.upC 47 1 [46, 43, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [46, 39, 63] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩, ⟨(m.upC 47 1 [46, 63, 15] (by decide)), (m.upC 47 1 [45, 43, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)), (m.upC 47 1 [45, 43, 15] (by decide))⟩, ⟨(m.upC 47 1 [45, 39, 63] (by decide)), (m.upC 47 1 [45, 39, 15] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 63, 15] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.upC 47 1 [43, 63, 15] (by decide)), (m.upC 47 1 [39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.sepC 48 (by decide)), ⟨(m.upC 48 0 [49, 50, 56] (by decide)), (m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : RootsRLRLL f :=
  ⟨linkRootsRLRLLL m, linkRootsRLRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRL {f : Assignment} (m : Model f) : RootsRLRLRL f :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 56, 32] (by decide)), (m.upC 48 0 [49, 56, 16] (by decide))⟩, ⟨(m.upC 48 0 [50, 56, 32] (by decide)), (m.upC 48 0 [50, 56, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [52, 56, 32] (by decide)), (m.upC 48 0 [52, 56, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide)), (m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)), (m.upC 48 1 [49, 56, 32] (by decide))⟩, ⟨(m.upC 48 1 [49, 56, 16] (by decide)), (m.upC 48 1 [50, 56, 32] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)), (m.upC 48 1 [52, 56, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 56, 16] (by decide)), (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 33] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 33] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.upC 49 0 [51, 53, 33] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)), (m.upC 49 0 [51, 33, 17] (by decide))⟩, ⟨(m.upC 49 0 [53, 33, 17] (by decide)), (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)), (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)), ⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRLRR {f : Assignment} (m : Model f) : RootsRLRLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [51, 53, 33] (by decide)), (m.upC 49 1 [51, 53, 17] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [51, 57, 33] (by decide)), (m.upC 49 1 [51, 33, 17] (by decide))⟩, ⟨(m.upC 49 1 [53, 57, 33] (by decide)), (m.upC 49 1 [53, 57, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)), (m.upC 49 1 [57, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)), (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)), (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩, ⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 0 [51, 54, 34] (by decide)), (m.upC 50 0 [51, 54, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [54, 58, 18] (by decide)), (m.upC 50 0 [54, 34, 18] (by decide))⟩⟩, ⟨⟨(m.lowC 50 0 [51, 48, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 54, 58] (by decide)), ⟨(m.upC 50 1 [51, 54, 34] (by decide)), (m.upC 50 1 [51, 54, 18] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [54, 58, 34] (by decide)), (m.upC 50 1 [54, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)), (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))⟩, ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 49, 35] (by decide)), (m.upC 51 0 [50, 49, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 55, 59] (by decide))⟩, ⟨(m.upC 51 0 [49, 55, 35] (by decide)), (m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [55, 59, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)), (m.upC 51 0 [55, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 49, 59] (by decide)), (m.upC 51 1 [50, 49, 35] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)), (m.upC 51 1 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 59, 19] (by decide)), ⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRLR {f : Assignment} (m : Model f) : RootsRLRRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)), (m.upC 51 1 [55, 59, 35] (by decide))⟩, ⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩, ⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩, ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 54, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)), (m.upC 52 0 [53, 54, 20] (by decide))⟩, ⟨(m.upC 52 0 [54, 48, 36] (by decide)), (m.upC 52 0 [54, 48, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)), (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 54, 48] (by decide)), (m.upC 52 1 [53, 54, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)), (m.upC 52 1 [53, 54, 20] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 36] (by decide)), (m.upC 52 1 [54, 48, 20] (by decide))⟩⟩, ⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)), (m.upC 52 1 [54, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [54, 36, 20] (by decide)), ⟨(m.lowC 52 1 [53, 48, 60, 36, 20] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : RootsRLRRL f :=
  ⟨linkRootsRLRRLL m, linkRootsRLRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRL {f : Assignment} (m : Model f) : RootsRLRRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)), (m.upC 53 0 [52, 49, 37] (by decide))⟩, ⟨(m.upC 53 0 [52, 49, 21] (by decide)), (m.upC 53 0 [52, 61, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)), (m.upC 53 0 [52, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [55, 49, 61] (by decide)), (m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)), (m.upC 53 0 [55, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [55, 61, 21] (by decide)), (m.upC 53 0 [55, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 61, 21] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩, ⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)), (m.upC 53 1 [52, 49, 61] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [52, 49, 37] (by decide)), (m.upC 53 1 [52, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [52, 61, 37] (by decide)), (m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [52, 37, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 37] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), ⟨(m.upC 53 1 [49, 61, 37] (by decide)), (m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRLRRRR {f : Assignment} (m : Model f) : RootsRLRRRR f :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)), (m.upC 53 1 [61, 37, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)), (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩, ⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)), (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩, ⟨(m.pinC 54 0 (by decide)), (m.pinC 54 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [55, 52] (by decide)), (m.upC 54 0 [55, 50] (by decide))⟩, ⟨(m.upC 54 0 [55, 62] (by decide)), (m.upC 54 0 [52, 50] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [52, 62] (by decide)), (m.upC 54 0 [50, 62] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 54 1 [55, 52] (by decide)), (m.upC 54 1 [55, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 62] (by decide)), (m.upC 54 1 [52, 50] (by decide))⟩, ⟨(m.upC 54 1 [52, 62] (by decide)), (m.upC 54 1 [50, 62] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38, 22] (by decide)), (m.sepC 55 (by decide))⟩, ⟨(m.upC 55 0 [54, 53, 51] (by decide)), (m.upC 55 0 [54, 53, 63] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)), (m.upC 55 0 [54, 53, 23] (by decide))⟩, ⟨(m.upC 55 0 [54, 51, 63] (by decide)), (m.upC 55 0 [54, 51, 39] (by decide))⟩⟩, ⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)), (m.upC 55 0 [54, 63, 39] (by decide))⟩, ⟨(m.upC 55 0 [54, 63, 23] (by decide)), ⟨(m.upC 55 0 [54, 39, 23] (by decide)), (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 63] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 53, 23] (by decide))⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 63] (by decide)), (m.upC 55 1 [54, 51, 39] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 23] (by decide)), (m.upC 55 1 [54, 63, 39] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 55 1 [54, 63, 23] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.pinC 56 0 (by decide))⟩⟩, ⟨⟨(m.pinC 56 1 (by decide)), (m.upC 56 0 [57, 58] (by decide))⟩, ⟨(m.upC 56 0 [57, 60] (by decide)), (m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)), (m.upC 56 0 [57, 24] (by decide))⟩, ⟨(m.upC 56 0 [58, 60] (by decide)), (m.upC 56 0 [58, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [58, 40] (by decide)), (m.upC 56 0 [58, 24] (by decide))⟩, ⟨(m.upC 56 0 [60, 48] (by decide)), (m.upC 56 0 [60, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)), (m.upC 56 0 [48, 40] (by decide))⟩, ⟨(m.upC 56 0 [48, 24] (by decide)), (m.upC 56 0 [40, 24] (by decide))⟩⟩, ⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)), (m.upC 56 1 [57, 58] (by decide))⟩, ⟨(m.upC 56 1 [57, 60] (by decide)), ⟨(m.upC 56 1 [57, 48] (by decide)), (m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLLR {f : Assignment} (m : Model f) : RootsRRLLLR f :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)), (m.upC 56 1 [58, 60] (by decide))⟩, ⟨(m.upC 56 1 [58, 48] (by decide)), (m.upC 56 1 [58, 40] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [58, 24] (by decide)), (m.upC 56 1 [60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 40] (by decide)), (m.upC 56 1 [60, 24] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)), (m.upC 56 1 [48, 24] (by decide))⟩, ⟨(m.upC 56 1 [40, 24] (by decide)), (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩, ⟨⟨(m.sepC 57 (by decide)), (m.upC 57 0 [56, 59, 61] (by decide))⟩, ⟨(m.upC 57 0 [56, 59, 49] (by decide)), (m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)), (m.upC 57 0 [56, 61, 49] (by decide))⟩, ⟨(m.upC 57 0 [56, 61, 41] (by decide)), (m.upC 57 0 [56, 61, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)), (m.upC 57 0 [56, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [56, 41, 25] (by decide)), (m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)), (m.upC 57 1 [56, 59, 41] (by decide))⟩, ⟨(m.upC 57 1 [56, 59, 25] (by decide)), (m.upC 57 1 [56, 61, 49] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)), (m.upC 57 1 [56, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [56, 49, 41] (by decide)), ⟨(m.upC 57 1 [56, 49, 25] (by decide)), (m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : RootsRRLLL f :=
  ⟨linkRootsRRLLLL m, linkRootsRRLLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRL {f : Assignment} (m : Model f) : RootsRRLLRL f :=
  ⟨⟨⟨⟨⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 56, 62] (by decide))⟩, ⟨(m.upC 58 0 [59, 56, 50] (by decide)), (m.upC 58 0 [59, 56, 42] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)), (m.upC 58 0 [56, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [56, 62, 26] (by decide)), (m.upC 58 0 [56, 50, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [56, 50, 26] (by decide)), (m.upC 58 0 [56, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 56, 62] (by decide)), (m.upC 58 1 [59, 56, 50] (by decide))⟩⟩, ⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)), (m.upC 58 1 [59, 56, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 62, 42] (by decide)), (m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 58 1 [56, 50, 42] (by decide)), (m.upC 58 1 [56, 50, 26] (by decide))⟩, ⟨(m.upC 58 1 [56, 42, 26] (by decide)), (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 63, 43] (by decide))⟩, ⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.upC 59 0 [57, 43, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 0 [63, 51, 43] (by decide)), (m.upC 59 0 [63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 63, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLLRR {f : Assignment} (m : Model f) : RootsRRLLRR f :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)), (m.upC 59 1 [58, 63, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩⟩, ⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)), (m.upC 59 1 [57, 63, 51] (by decide))⟩, ⟨(m.upC 59 1 [57, 63, 43] (by decide)), (m.upC 59 1 [57, 63, 27] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 59 1 [63, 51, 43] (by decide)), (m.upC 59 1 [63, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [63, 43, 27] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.sepC 60 (by decide)), (m.upC 60 0 [61, 62, 56] (by decide))⟩⟩, ⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)), (m.upC 60 0 [61, 56, 44] (by decide))⟩, ⟨(m.upC 60 0 [61, 56, 28] (by decide)), (m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)), (m.upC 60 0 [56, 52, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 52, 28] (by decide)), (m.upC 60 0 [56, 44, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)), (m.upC 60 1 [61, 56, 52] (by decide))⟩, ⟨(m.upC 60 1 [61, 56, 44] (by decide)), ⟨(m.upC 60 1 [61, 56, 28] (by decide)), (m.upC 60 1 [61, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)), (m.upC 60 1 [62, 56, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 52, 44] (by decide)), (m.upC 60 1 [56, 52, 28] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)), (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩, ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), (m.upC 61 0 [60, 63, 29] (by decide))⟩, ⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.upC 61 0 [60, 53, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 0 [63, 57, 53] (by decide)), (m.upC 61 0 [63, 53, 45] (by decide))⟩, ⟨(m.upC 61 0 [63, 53, 29] (by decide)), (m.upC 61 0 [63, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 0 [53, 45, 29] (by decide)), (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩, ⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), (m.upC 61 1 [60, 63, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 63, 45] (by decide)), (m.upC 61 1 [60, 63, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.upC 61 1 [63, 57, 53] (by decide))⟩, ⟨(m.upC 61 1 [63, 57, 45] (by decide)), ⟨(m.upC 61 1 [63, 57, 29] (by decide)), (m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRLR {f : Assignment} (m : Model f) : RootsRRLRLR f :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)), (m.upC 61 1 [63, 45, 29] (by decide))⟩, ⟨(m.upC 61 1 [57, 53, 29] (by decide)), (m.upC 61 1 [57, 45, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩, ⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)), (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)), (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩⟩, ⟨⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [63, 58, 54] (by decide))⟩, ⟨(m.upC 62 0 [63, 54, 46] (by decide)), (m.upC 62 0 [63, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 0 [60, 54, 30] (by decide)), (m.upC 62 0 [54, 46, 30] (by decide))⟩, ⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)), (m.upC 62 1 [63, 60, 54] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)), (m.upC 62 1 [63, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [63, 54, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [58, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [58, 54, 30] (by decide)), (m.upC 62 1 [54, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩, ⟨(m.upC 63 0 [62, 61, 59] (by decide)), ⟨(m.upC 63 0 [62, 61, 47] (by decide)), (m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : RootsRRLRL f :=
  ⟨linkRootsRRLRLL m, linkRootsRRLRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRL {f : Assignment} (m : Model f) : RootsRRLRRL f :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [62, 47, 31] (by decide)), (m.upC 63 0 [61, 59, 55] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 55, 47] (by decide)), (m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)), (m.upC 63 0 [59, 55, 47] (by decide))⟩, ⟨(m.upC 63 0 [59, 55, 31] (by decide)), (m.upC 63 0 [59, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)), (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))⟩, ⟨(m.lowC 63 0 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)), (m.upC 63 1 [62, 61, 47] (by decide))⟩, ⟨(m.upC 63 1 [62, 61, 31] (by decide)), (m.upC 63 1 [62, 59, 47] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 59, 55] (by decide)), (m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 59, 31] (by decide)), (m.upC 63 1 [61, 55, 47] (by decide))⟩, ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 1 [59, 55, 47] (by decide)), (m.upC 63 1 [59, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 47, 31] (by decide)), ⟨(m.upC 63 1 [55, 47, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRLRRR {f : Assignment} (m : Model f) : RootsRRLRRR f :=
  ⟨⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)), (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩, ⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)), (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)), (m.bitC 0 0 (by decide))⟩, ⟨(m.conC 0 (by decide)), (m.bitC 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), (m.bitC 0 3 (by decide))⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 0 5 (by decide)), (m.conC 5 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩, ⟨⟨(m.bitC 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩, ⟨⟨⟨(m.conC 11 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 3 0 (by decide)), (m.bitC 3 1 (by decide))⟩⟩, ⟨⟨(m.bitC 3 2 (by decide)), (m.bitC 3 3 (by decide))⟩, ⟨(m.bitC 3 4 (by decide)), ⟨(m.bitC 5 0 (by decide)), (m.bitC 5 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 5 2 (by decide)), (m.bitC 6 0 (by decide))⟩, ⟨(m.bitC 6 1 (by decide)), (m.bitC 6 2 (by decide))⟩⟩, ⟨⟨(m.bitC 6 3 (by decide)), (m.bitC 6 4 (by decide))⟩, ⟨(m.bitC 6 5 (by decide)), (m.bitC 7 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 2 (by decide)), (m.bitC 7 3 (by decide))⟩, ⟨(m.bitC 7 5 (by decide)), (m.bitC 8 0 (by decide))⟩⟩, ⟨⟨(m.bitC 8 1 (by decide)), (m.bitC 8 2 (by decide))⟩, ⟨(m.bitC 8 4 (by decide)), (m.bitC 8 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 9 0 (by decide)), (m.bitC 9 1 (by decide))⟩, ⟨(m.bitC 9 3 (by decide)), (m.bitC 10 0 (by decide))⟩⟩, ⟨⟨(m.bitC 10 1 (by decide)), (m.bitC 10 2 (by decide))⟩, ⟨(m.bitC 10 3 (by decide)), (m.bitC 10 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 (by decide)), (m.bitC 11 1 (by decide))⟩, ⟨(m.bitC 11 2 (by decide)), (m.bitC 11 3 (by decide))⟩⟩, ⟨⟨(m.bitC 11 4 (by decide)), (m.bitC 11 5 (by decide))⟩, ⟨(m.bitC 12 1 (by decide)), ⟨(m.bitC 12 2 (by decide)), (m.bitC 12 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLLR {f : Assignment} (m : Model f) : RootsRRRLLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 13 0 (by decide)), (m.bitC 13 1 (by decide))⟩, ⟨(m.bitC 13 2 (by decide)), (m.bitC 13 3 (by decide))⟩⟩, ⟨⟨(m.bitC 13 4 (by decide)), (m.bitC 13 5 (by decide))⟩, ⟨(m.bitC 14 0 (by decide)), (m.bitC 14 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 14 2 (by decide)), (m.bitC 15 0 (by decide))⟩, ⟨(m.bitC 16 0 (by decide)), (m.bitC 16 1 (by decide))⟩⟩, ⟨⟨(m.bitC 16 2 (by decide)), (m.bitC 16 3 (by decide))⟩, ⟨(m.bitC 17 0 (by decide)), (m.bitC 17 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 17 4 (by decide)), (m.bitC 18 1 (by decide))⟩, ⟨(m.bitC 18 2 (by decide)), (m.bitC 18 4 (by decide))⟩⟩, ⟨⟨(m.bitC 18 5 (by decide)), (m.bitC 19 0 (by decide))⟩, ⟨(m.bitC 19 1 (by decide)), (m.bitC 19 2 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 19 3 (by decide)), (m.bitC 19 4 (by decide))⟩, ⟨(m.bitC 19 5 (by decide)), (m.bitC 20 0 (by decide))⟩⟩, ⟨⟨(m.bitC 20 1 (by decide)), (m.bitC 20 2 (by decide))⟩, ⟨(m.bitC 20 3 (by decide)), ⟨(m.bitC 20 4 (by decide)), (m.bitC 20 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : RootsRRRLL f :=
  ⟨linkRootsRRRLLL m, linkRootsRRRLLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRL {f : Assignment} (m : Model f) : RootsRRRLRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 21 0 (by decide)), (m.bitC 21 1 (by decide))⟩, ⟨(m.bitC 21 2 (by decide)), (m.bitC 21 3 (by decide))⟩⟩, ⟨⟨(m.bitC 21 4 (by decide)), (m.bitC 21 5 (by decide))⟩, ⟨(m.bitC 23 0 (by decide)), (m.bitC 23 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 23 5 (by decide)), (m.bitC 25 0 (by decide))⟩, ⟨(m.bitC 25 1 (by decide)), (m.bitC 25 2 (by decide))⟩⟩, ⟨⟨(m.bitC 25 3 (by decide)), (m.bitC 25 4 (by decide))⟩, ⟨(m.bitC 25 5 (by decide)), (m.bitC 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 26 1 (by decide)), (m.bitC 26 2 (by decide))⟩, ⟨(m.bitC 26 3 (by decide)), (m.bitC 26 4 (by decide))⟩⟩, ⟨⟨(m.bitC 26 5 (by decide)), (m.bitC 27 0 (by decide))⟩, ⟨(m.bitC 27 2 (by decide)), (m.bitC 27 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 28 0 (by decide)), (m.bitC 28 1 (by decide))⟩, ⟨(m.bitC 28 2 (by decide)), (m.bitC 28 3 (by decide))⟩⟩, ⟨⟨(m.bitC 28 4 (by decide)), (m.bitC 28 5 (by decide))⟩, ⟨(m.bitC 29 0 (by decide)), ⟨(m.bitC 29 1 (by decide)), (m.bitC 29 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRLRR {f : Assignment} (m : Model f) : RootsRRRLRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 29 3 (by decide)), (m.bitC 30 1 (by decide))⟩, ⟨(m.bitC 30 3 (by decide)), (m.bitC 30 4 (by decide))⟩⟩, ⟨⟨(m.bitC 30 5 (by decide)), (m.conC 5 (by decide))⟩, ⟨(m.bitC 31 0 (by decide)), (m.bitC 31 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 31 2 (by decide)), (m.bitC 31 3 (by decide))⟩, ⟨(m.bitC 31 4 (by decide)), (m.bitC 31 5 (by decide))⟩⟩, ⟨⟨(m.conC 11 (by decide)), (m.bitC 32 0 (by decide))⟩, ⟨(m.bitC 32 1 (by decide)), (m.bitC 32 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 33 0 (by decide)), (m.bitC 33 2 (by decide))⟩, ⟨(m.bitC 34 0 (by decide)), (m.bitC 34 1 (by decide))⟩⟩, ⟨⟨(m.bitC 34 2 (by decide)), (m.bitC 34 3 (by decide))⟩, ⟨(m.bitC 34 4 (by decide)), (m.bitC 34 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 (by decide)), (m.bitC 35 1 (by decide))⟩, ⟨(m.bitC 35 2 (by decide)), (m.bitC 35 3 (by decide))⟩⟩, ⟨⟨(m.bitC 35 4 (by decide)), (m.bitC 35 5 (by decide))⟩, ⟨(m.bitC 36 0 (by decide)), ⟨(m.bitC 36 1 (by decide)), (m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 36 4 (by decide)), (m.bitC 36 5 (by decide))⟩, ⟨(m.bitC 37 0 (by decide)), (m.bitC 37 1 (by decide))⟩⟩, ⟨⟨(m.bitC 37 2 (by decide)), (m.bitC 37 3 (by decide))⟩, ⟨(m.bitC 37 5 (by decide)), (m.bitC 39 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 39 1 (by decide)), (m.bitC 39 2 (by decide))⟩, ⟨(m.bitC 39 4 (by decide)), (m.bitC 39 5 (by decide))⟩⟩, ⟨⟨(m.bitC 41 0 (by decide)), (m.bitC 41 1 (by decide))⟩, ⟨(m.bitC 41 2 (by decide)), (m.bitC 41 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 4 (by decide)), (m.bitC 41 5 (by decide))⟩, ⟨(m.bitC 42 0 (by decide)), (m.bitC 42 1 (by decide))⟩⟩, ⟨⟨(m.bitC 42 2 (by decide)), (m.bitC 42 3 (by decide))⟩, ⟨(m.bitC 42 4 (by decide)), (m.bitC 42 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 43 0 (by decide)), (m.bitC 43 1 (by decide))⟩, ⟨(m.bitC 44 0 (by decide)), (m.bitC 44 1 (by decide))⟩⟩, ⟨⟨(m.bitC 44 2 (by decide)), (m.bitC 44 3 (by decide))⟩, ⟨(m.bitC 44 4 (by decide)), ⟨(m.bitC 44 5 (by decide)), (m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRLR {f : Assignment} (m : Model f) : RootsRRRRLR f :=
  ⟨⟨⟨⟨⟨(m.bitC 45 1 (by decide)), (m.bitC 45 5 (by decide))⟩, ⟨(m.bitC 46 0 (by decide)), (m.bitC 46 1 (by decide))⟩⟩, ⟨⟨(m.bitC 46 2 (by decide)), (m.bitC 46 3 (by decide))⟩, ⟨(m.bitC 46 4 (by decide)), (m.conC 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 46 5 (by decide)), (m.bitC 47 0 (by decide))⟩, ⟨(m.bitC 47 1 (by decide)), (m.bitC 47 2 (by decide))⟩⟩, ⟨⟨(m.bitC 47 3 (by decide)), (m.bitC 47 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), (m.bitC 47 5 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 1 (by decide)), (m.bitC 48 4 (by decide))⟩, ⟨(m.bitC 49 0 (by decide)), (m.bitC 49 1 (by decide))⟩⟩, ⟨⟨(m.bitC 49 2 (by decide)), (m.bitC 49 3 (by decide))⟩, ⟨(m.bitC 49 4 (by decide)), (m.bitC 49 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 50 0 (by decide)), (m.bitC 50 1 (by decide))⟩, ⟨(m.bitC 50 3 (by decide)), (m.bitC 50 4 (by decide))⟩⟩, ⟨⟨(m.bitC 51 0 (by decide)), (m.bitC 52 0 (by decide))⟩, ⟨(m.bitC 52 2 (by decide)), ⟨(m.bitC 52 4 (by decide)), (m.bitC 53 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : RootsRRRRL f :=
  ⟨linkRootsRRRRLL m, linkRootsRRRRLR m⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRL {f : Assignment} (m : Model f) : RootsRRRRRL f :=
  ⟨⟨⟨⟨⟨(m.bitC 53 1 (by decide)), (m.bitC 54 0 (by decide))⟩, ⟨(m.bitC 54 1 (by decide)), (m.bitC 54 2 (by decide))⟩⟩, ⟨⟨(m.bitC 54 3 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 54 4 (by decide)), (m.bitC 54 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 55 2 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 55 4 (by decide)), (m.bitC 55 5 (by decide))⟩⟩, ⟨⟨(m.bitC 56 0 (by decide)), (m.bitC 56 1 (by decide))⟩, ⟨(m.bitC 56 2 (by decide)), (m.bitC 56 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 56 5 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 59 0 (by decide)), (m.bitC 59 1 (by decide))⟩⟩, ⟨⟨(m.bitC 59 2 (by decide)), (m.conC 8 (by decide))⟩, ⟨(m.bitC 59 3 (by decide)), (m.bitC 59 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 59 5 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.conC 1 (by decide)), (m.bitC 61 0 (by decide))⟩⟩, ⟨⟨(m.bitC 61 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 61 2 (by decide)), ⟨(m.bitC 61 3 (by decide)), (m.bitC 61 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem linkRootsRRRRRR {f : Assignment} (m : Model f) : RootsRRRRRR f :=
  ⟨⟨⟨⟨⟨(m.bitC 61 5 (by decide)), (m.bitC 62 0 (by decide))⟩, ⟨(m.conC 6 (by decide)), (m.bitC 62 1 (by decide))⟩⟩, ⟨⟨(m.bitC 62 2 (by decide)), (m.bitC 62 5 (by decide))⟩, ⟨(m.bitC 63 0 (by decide)), (m.bitC 63 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 63 5 (by decide)), (m.unitC 2 0 (by decide))⟩, ⟨(m.unitC 2 1 (by decide)), (m.unitC 4 0 (by decide))⟩⟩, ⟨⟨(m.unitC 4 1 (by decide)), (m.unitC 11 0 (by decide))⟩, ⟨(m.unitC 13 0 (by decide)), ⟨(m.unitC 19 0 (by decide)), (m.unitC 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.unitC 22 0 (by decide)), (m.unitC 22 1 (by decide))⟩, ⟨(m.unitC 25 0 (by decide)), (m.unitC 26 0 (by decide))⟩⟩, ⟨⟨(m.unitC 28 0 (by decide)), (m.unitC 31 0 (by decide))⟩, ⟨(m.unitC 35 0 (by decide)), (m.unitC 37 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.unitC 38 0 (by decide)), (m.unitC 38 1 (by decide))⟩, ⟨(m.unitC 41 0 (by decide)), (m.unitC 42 0 (by decide))⟩⟩, ⟨⟨(m.unitC 44 0 (by decide)), (m.unitC 47 0 (by decide))⟩, ⟨(m.unitC 49 0 (by decide)), ⟨(m.unitC 59 0 (by decide)), (m.unitC 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
end Cert033455
namespace Q7.Orbit033455
open Cert033455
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 54, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit033455
namespace Packed033455
open Replay
def s0 := Cert033455.trie
theorem start {f : Nat → Bool} (c : Cert033455.Roots f) : Good f s0 := init c
end Packed033455
namespace Packed033455
open Replay
def a0 : List Nat := [5100441600,9395408897,17985343490,39464374276,52349734917,28589718409223,46181904453640,81366276542473,151735020720138,46182978195467,81367350284300,151736094461965,151738241945614,151742536912911,327691245096976,362875617185809,433244361363474,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,42685992985,37386885304347,72572331266076,107756703354909,178125447532574,72572331135007,107756703223840,178125447401505,178129742630947,178134037598244,318896225947685,354081671909414,389266043998247,459634788175912,354081671778345,389266043867178,459634788044843,389270339096620,459639083274285,459643378241582,50583172649007,332092513292336,340888606314545,393665164447794,464033908625459,340889143185460,464034445496373,72576089821238,72576089690167,138547324489784,208916068667449,68176969437242,138546787487803,208915531534396,208924121731133,354085430464574,354085430333503,420056665133120,490425409310785,349686310080578,420056128131139,490424872308804,420056128000069,490424872177734,490433462374471,217713235562568,94568470122569,217714846175306,367281180872779,376077273894988,499222576205901,156149175390286,164945805283407,217722363416656,437658516033617,446454609055826,499231167189075,499231704059988,464048405712981,64700649559,68458614872,248518890786906,248518890000475,248518888951900,248517816258653,248517815210078,530027156901983,530027155853408,31947657313,33021399138,31409672291,31408623716,33021464677,31947067494,31946543207,31945494632,33020809321,33020285034,33019236459,26577834092,26576785517,22281818222,3664450022650534889795930886255,66311590000,67385331825,65774129266,65773604979,65772556404,67385397365,66311000182,66310475895,66309427320,67384217721,67383169146,56645750907,302267762492004626020765820,274910391472253,266113224183934,266113223659647,266113222611072,274909317206145,274909316681858,274909315633283,257312835670148,257312834621573,257308539654278,547622564827271,547622564302984,547622563254409,538817880297610,279308438048907,266113761120396,266113760596109,266113759547534,261711418069135,261707123101840,560817778692241,547623101763730,547623101239443,547623100190868,543220758712469,543216463745174,279309511921815,274910928015512,274910927491225,274910926442650,270504289996955,560818314645660,560818313597085,552017926656158,552017925607583,552013630640288,283708095303841,279301456892066,560810797535395,297428516916237805762154663,3723878398533872686337485443241,25962752060549764298616001279201450,4864100920265314480,3723878398533530390769667051698,2466273990019768437023133438132,2466273990019768175309298045113,3169281252668908119269103407291,137394981971901297703154017400068327541227433693379,2436538037502888989452999004356,3377255188124370147898277368008,85080409278156757989700030698426601679,108812621969224267347792088,4486062474085011675,112483799260,82955899101,111413072094,113023684831,101210689760,272040779628483008852365539,112486027492,2535573241236087290407286214887,113021456616,4169522296563682141103287046377,1911609144309572040648746340586,3525801946881099906468215394549,3050424504443971339747316076790,101210296567,3060334074553449714211733901560,309521760131528172886528249,309521760131528168855769339,4576185047929950464,19797860331229861368527598199148804,2535573241236033231813224206597,2535534550739270582694312939783,110874038536,83493556489,642530209001119204771914347996288599593227,2535534550886808491091391189261,2535534550886916610473971421454,2228519376366713533253748035864,28883300206072406860227962932957465,116241764634,101209510172,3458898668467163421,309521760131528172617109791,658865096222756303902982649870322852565280,38075268793209763008802,3495149591802810660,319167042423477280056840486,24795162540335207420199,29517817253581004345640,29517817271173190390057,324003336069786156507730218,593744332591406,42417525042,336089347386791491111817523,336094069753274360757031220,336094070185633119124132149,26861305980577678692662,31583672463447323906359,31584104809011551473976,31584104822205691007289,340925640961069163683057978,340930363327552033328271675,340930363831959589640278332,27451601799733551108413,32173968282603196322110,32174472685761461817663,32174472690159508328768,43388579617984232886594,43388579648770558464324,4143681137921823046,4143711924247400776,43978082803605688095050,43978947494734143230284,43978947525520737538382,367529978328339607594733903,367529978598566581426983248,120960507810129,129756600832338,129757137703251,120959970414932,120959969890645,402469848453462,411265941475671,398071264547160,398071264022873,411266478346586,402469311058267,402469310533980,411265404080477,411265403556190,384457006108538435426783583,384457006108538434353041760,384457006090513040727282017,37487243142355005411682,37487243142353931669859,37487225116960305910116,48110657940855061549414,48110946171231213261160,48110946202017538838890,4143751515256983916,4143782301851160942,4143782301582561648,48701314047981123604850,4215817906461675892,406215605132538870822867317,406215605402765844655116662,406215605402765843581374839,35421514079465256784248,35421784306438015291769,191337842971002,200133935993211,186939259064700,186939257491837,200134472864126,200133398598015,472847183614336,481643276636545,468448599708034,468448598135171,481643813507460,472846646219141,481642739241350,481642737668487,423142632912737698654917000,423142632912737697581175177,423142632894712303955415434,37487819673484642947467,37487819673483569205644,37487801648089943445901,226526510551438,235322603573647,222127926120848,222127925072273,516831405248914,230925093933459,230925093015956,230925091967381,226525972763030,226525971714455,226518455521688,512434434576793,543221297156506,512434433659291,512434432610716,508035313406365,508027796165022,239722260697503,239722259911072,239722258862497,516831406559650,516824963060131,54014336708352823988645,4576185049811194279,2416724952245224838518158954921,2228558066273847025726026191275,393640733708717,111947714990,115168154031,494823455625649,5709649635920062280547931915767385531901546931,33208048573709768364470,115169989047,3733767406867821438183016108473,101211345338,27585225972093525728077428048925115,696978715322273208261364538733333513376188,112544012172905361695134014527699003686273401098685,87048562510824029707964865,261159709220025824889737666,110875218371,79794122149425116526809543,93156446664,3179141250915274771734955692490,4053716875230843340,111409926605,59622146906760527679950,112486945231,102285611472,91884856085092906186183124,4053730105611522517,2535602256193645827648314446298,24664648149867536805803188774506971,301058836456195225305223644,301058836456215016514523613,102285087198,696981374102783336587683127520878750470623,2535534551182082530049149669856,3477168184817029601,128950532044904612465469050751841079779,494832045822437,1862241785528995819006381937814351081312742,309518217924313865796751848,259947093583189105867461098,149551862019433668832325312255271801328,2436538037502888996056511517169,2228549598922160290212132721141,3733733552221550857218265715191,111950074360,102286266873,696981374102832885625458049498727904449019,91545702908,3377206820907361338047317938685,31437053366340579103230,57555030535047049515519]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8564399771828145391069955335230969349401252847190362853773736945362999201851590802539063444285975551767861425009411581871671761880038781155395146423809044936642489022420165577846223384612794280400393447056409792371301553821870827978300795380390805669064985525013810796063353706626997494504755976897571989134994999993644027746690410079738648077784785928721089548772237399834539794547195967003196601529252011155108125624393418344151570506665538282335700292328458223894553786234917098353262374574369256895316168517952936847325328074447839534431137433341159720528493587016641344504416113259666880429902125857925844329433785567054533440979294310445943588927742343476785809485225901799476914290208787365833367309725970965205700751300457206095739440308185259548395436535377620672675852315978322167771803982365565123999861821974717195859534399308766505736612656502981269281264709026524687941033515093858976578701320963887379120193567776237585875642581383739633431678242831150166675588739549013512819137360034178173634859611932104986204629567949370681192690916218677901364359394768386972233445916199601307647825685388993233719056998965689899737265947953690500913158807676970121764425772056496646863794149992306895461985449434200734351465503412187159162769352962961736273833641629447075305418250386325829493802997935020964018337848210594390838078667236216577600232018850311144139422040644504868632077833041442358235622239918412186123474332319748872689979745159496438453821833350400623372788962847927094741817223537020701470823652583415108092990446745125005350700181099362701244193610246971292527133633415941307419761826652688185487063529195357282522966344518339507686624814224888589483822850310549975153077340760652873446163610541009192530397496048248667730791991167714468794040624154331967814458913067710030307250576478553773488093870519694148051527102612320670373180053871847850146898620995895363514607436716395015981910775058511480728452964465724318442519102642966200064766483460728705166327813339186087028257241660391294329137903142384695374813683210252549343612866787470648359952526057231974377900817141551729346042053611727545913432160399473606472025589767181319047260492542070488665333680477368064599687056684519387495613577034223337235984682646128592645216926006589870716107145055786935115781237212538016206832921463040088511723832306804708484200313409445343867179026777779686133054039767841230125987420023087597639139759060107282180694135496474078404812324894595304816487528292087316385450819388369577815702011155026261804112159810987387060317376422426231163451600987167853218383181231188203774249062276287776774293015100739758906061053990922338524010918882469156281029907150724825311114945357224705457889732183090403547077328274085390463727233459136558409878851737237897548753143467778150076221401826558608396284949161497435669555744757864398337010290869548256962619487803816571133622261578635409827731879592007988902303114477539427981187723394885544746992055006461944548887324622894337231602594353380994172290045030206561795788904508565545062237428303985810173409490357233274166070076334939077350347036078269663542388064645819859211366890665862991729984648740587383713405537033744668242131612075563046962556303232130387463658951606146216071982456882855509951089301798415540787927276927506133949466968176668219042398544689522561211804957790842419378222250094642446305796408542280030842428229151371642836517270349561009362502846070578554765553912899804425666776334384150657184221481954245667626444810615057921402942470687556342664966393233045747896677190467818197714361940261694009604288807965503604933431822862610456794602598037452654092906883356775221096896339591253061775093034763702904900889709584407757533532357888283921623885946173035269034683588077654938887706304648648845768240346815489330986481078392081914393093440373627364825321015447288341744313757973726798662901012761880187993232014881387427872467458508498911659179701176248794700997790997901996730885787054129023729210268594224645630918860227423965340053274805902273150102740109572046255682471390386168575299742863853370067662616698275292776616654871099884038960264065449029869949316061547195403350179872547319180674291811904692020801236475706337778069659248924557314)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [301050571432061097470530049,85639795203,110875087364,3377243094290768918002879107590,2416730997464690427725804638730,102284104204,3169357424292756897252252848653,2436538037502888996050068771342,297423793883118828311482895,3050424501049698376993331089936,3773387537181828752553629454866,2535602259293131170995455693331,111410909716,84567364117,3119751561396466806824578519574,3773396000105323967916474634775,696981374102832885625458265680306111255064,2139420335421424096917827752477,2139420334093006322031607288353,2060141394480546736185683612280,3525793482629348993020049101433,1938453072505084509250413354159590314480250,272038565190435066119492258,2069153403604909313644324564816467725259427,261154986114869045418922663,272040779520277853895496363,921985394943458687084752292419718181529935243631301326,3436669047156874682105584227025,208698694055417311694596511597906006739,295010370147117771402613461,261159709220025824889836246,4053699314454565591,28072063234584859884795290085921496,36159041524856930374362,111411499739,631633200001292682669240756984256817009374,114632069855,91546620640,2535528505667450616566849016546,3477168185890771683,2535534550886862565076735365862,85080409565397538043753073525094224616,85080409446555293977154618759897027306,261159709057889641234731756,3733767409229292912193014207216,10385792168768809210337252948447986,272040188684022335027122938,3050424501787622185336264332028,2535573241236033247208534971135,116242682624,3369037809536471811,27599445970499892843268,265991427100934532141814533,297428516826132819005346566,24989077562165530448401333295387400,3436632779086633868915584406281,3377240670830688905012785582859,631622565933907760608991022519300987163404,3723869935315049452601081598733,265991427100916909890769678,2535534550886844546280179372815,297428959638095574791590672,95842636561,91545834258,2228558062140731386156382819091,3525793483219698919138024067860,27585225979347966233626715557073685,205376111140952778430257856206034572061,135406923713236865112347425,27585225991437224429762012187857700,1049852948912125646493280506661,2476107384224474260748643504935,696978715159934722614811496354023416271657,494823455757099,85080409565397537748298897181458961197,20284638161718386992835151904281391,309518217924318261964444464,226643191116515259533446286412783293240,658863766345723427390424540610188234330941,144237546115305532049136850800791130956,111411237709,86177911630,28042438110221288936272,2535534550886916610467528741714,2139393735511185351965554250586,80426164191528603907030097120327242588,9817646994826985257848702226797405,20122269936480878729466157795513193,302264220284781517201019813,4053730089503626150,1393946130908349613678200727104864604033962,1897336629916115947419253765117026259980490077689211329852593458509972529775776718,111412286415,94767059920,4100168640143597696259904115665,204332814316057690396070868,2535534550886916610467528741846,73448664821338147038643200256491833352631467250660,40378462699930931625929566814812798510082505113718409833092085,6277844119767925242589842230614277088327477070563048559615]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 36830580525168306205219270235584736215113177702513118616948158455553514445105135842011380459638447213305413631600801066311463870827019336602220788727182193784717494834281654078810143552931212433799795489267385163688269593176918154405557139611172974798541154502320248610664648490360520064374005821709448134726944476763224470210400826052706759220679706505606820794139324038723903579350051959020980849701198517575668465434982191880817476930420275898991289996746895720871881753170111560933483185045552239216187425166658778368216391488153957888426936410399267128363211862004445909643028430767541456355056766082419769191470114916637237299247962342764497074097891930355102278417447577402872661205801677484016315346438605236505203750249228847553457576752358790884078960190852142854886765983116674268594772852084078357629303265816225055924818080499627681407867924907277639422860766512582207463791009088768183623523659802654421911343568649658566864570438659486670750045151678419134958602705001072887772665113886912449521585209785702310051297598771951219448697364202772010959140795891418071047520521768750434778398840188872965303399185943665802315984176005521391977277957361272112786113091182049553341539717793713912207731635132787738853929139961432476947207071589757862964380255266922046972715496817920186202064754052572195396827936949525438507595203113974043669622410942874365876980547623982344422110213932199114618971996909528048731417171840074418340677628008994883603089053716509416307855346313321642358212327264174662329306412680865679916332410461525106402329140282288974267787928937189962989421906060153820649634189133592136080968027121216161075638048037625093328734022165600708711326456048452638562377614832729662385618696591064937982405051827476406449038614802275320686424602442383107453867607238752168313567652184642018725830686465012563941609664647615128654153220581501959417532473893589953855155258179438459031952938014841008216168151991774573675254656923687771590491529900014457890869061942060161821136457525380280895735237604466415789688937229984725364688784869619994083634070246694178310604139045703750707108053029973777876502878701217246712872587519732135940754393176978044943011571800914531333215590916004491596925653985320323798434489164221780711948859067251868835499384747327172009365183372579958326376937644277417327917072297880188638048671426708015506122038143235794021577940364605313278753253940940353083948051576918889847418367511855685675825177529505151087869491094353753074208254418587385160862729112591718257924754373797531059590822369224533998762614676438620701191893903819378882164673562079170185005685835419651974297717458791425086515674319167611325633529925612989709328002367877254880332418990990147111311783327577454341588035376558194090476717598314984668699987870560546089868019138774386111541017950412580597263387221322194380548635464206770951816746532713056265843031196304977898842309003698537955512939187845615650149304919831684269017604763309043247037377895094072120068530197301168926493430249829524293383846954764746175463417747221704030769241530422693632876120838946153688872988544626749618022253098)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [110874170380,3945498561837077522,4120135269016985160607701144619,85080409288097760022554100975417300012,144237546115328502820895684005821289524,3733767402144878424183733359669,126291913794041023886546538455541093432,309513052259448690256647225,3367337155239384912206964069468,15254045909120955225407124975555736,1034583356583750358581312643202679648982175,309517775202462680950510752,3377211657200935615718815569060,64474616915991933141948237692260455592,17525992734859062564842389647299760,2139382856949714274574506661041,3060299007143878265344639767736,170159033842981755494645469188905407795,3050424500459384547833505518900,144237546432320941981885463717309191489,4017560535131854149,13827975677488480136914958994557705413433300294,41525489723387704187843062934304684188932022301043637649272486892147086667,142237213195982034311784818781398373713,1017766366247593110846914709714342408694364837251782038,251514216331257483654376684377134630795977429579725633810294811054114894812607,41525489723387704187843066222683368183463588259334511260909281117995308480,2810521061762438593,528174730519450320312138233037765252355524,372358007887384040822150598,680629206268005461438967480009559093155275,149556000185657654761227931595687499213,85080409585215458709241513236511725010,302259202175828143478117844,2109692847745798587875999356374,80427868003064573115442602205338277335,8341344485616481544999121628405978750838511071,194660523972894921910556129,243021246106349826525369828,2709777444828832029030262572333911490124697941041542163515644433536499,1990826422358830677128588695028,682967355742514860935930290415207042588219150962340881954989446655]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 240096407630280952287682457311735315992472559249073708982139809184524752420705885184768296327677089097105842682396287475159618074618605479479169206265494340591080332731756834526532745975805850837994786119038658058620719115451981128228911851559644018519175968541705716483284493337131470152902977680028553515681128361675339338835537183122133193956725083701996679141304292922369502413900852791409224019553436162237600664063213921507663126478521369694020270748943930650743523355550917150886935160725208292828753890532339743146998420022893485918746574344389070052247175397123875787817290897295146437497638769653202663393584350760794154946707652942510925138401680884203841328977745338102443648112694654233879090786773347872866898846710860793540100080059501394187027798666194536922963746071443278299303720590730676691498494092839702364010367481977130855179177642098149947760216346214096705384355931452633198068077355256222548436392420882476909738965193657748631381288446824277372246539376196819865982410112628329154809416395831736614152060315678024305361190579949691969766869396992987602977227862483968563587382223243587613606520952970707308122796478521245960958883688039834391748614497583694022903332415898005477536393480491840914627029240783597132497905886050978479333534036741566616744658005842202083264831370694320374472991745115887536647058894168386015363093733836538009156466910097432959095898686226701366790764154131847807701842278168292263191297151994544962085827030983277050286719980871957115496596609424780266239951498064635955956719147410345197321996944742124648224716179940259226028245751772736773588456475044390166715346641466102234623571737904358339054452468952358304593639556840988194396945750325965176556208841141881886427945673755441697352151089674730054739550056464034653569230284899523810981303337073638904480898905394588624697099627103132064494903932172521368055548089978598574962028197504105545145523067500474836524378527711047707525963349076861463670151907876840044130500749045128206741556526667683467157023624076334071145106944836388735643000641881929321555471147463199095005553671427910620268564746108481045065031602396682181703228177157807057670620540723181045851689751108999753458165624989523326316746790411457486728275902168440329242292662997584499867838155220975753091762259112438543666104518645020051638710317675483120489501014976075979540699404247320260731941917335832680206098553558111469996452395397973278586978496984042694580590378824335775604907145802813502308131230454400921281933334120551671562221843399319331245840102325318544853128659922400194383426184559038700587144022516861683300214209718867383754552637819410536270351076025072152688214616004447523981926784610019934298866219030776456847290154164226759986825216844449811168156533519135060702198019632982739968364467751583204920650114905568807969074207076977818623069405634034811537862636513396354591978940800548)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [51427412402284460687181980800983665048006321532005125764322960,3116836226643400337,146230333621865157749567213372026033811,301055294393100497089926866,1851279645574548188374347727761441095816922,601691827591811433266294647457449307418130432777656035,1687985307649861127426185258592231353816806,309512757039468324679849703,251514216331257483654376684377134630795977429579735540958124494760744031917924,421293362399514309257170614987658237897522750473027970655034972076,16772033388522971013154644739885347601294038959,680629206673653653512000888488504118876082,1897319440592252634788050560319612026931947745486186908228322627422726158134155209,9279110462895030204034590655572139006877360788157146872275246659436892578225631944736631450638317,280464668122674135759398903967431163324964110974062056477358529947625274808309,137396498172124980510321365743890527838446644107256,510162259972627897438181994562826789301793016324827403612257261567]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2142275402774195646876788546320286785523943816333886489406824935243376952346965040197303898932019418523118100698970935740708549978093034595013223088609122538630203361983204824138345424894160325621548111841346027919473254011463453822996546789898655571527693865297966254576940068695508630512496764235551325097187856542915709839553366423264925039549904090705806800492172484970773527035398744367241992071834273571634459163875117398086321100029740697892179905798300971045012205942351021754885334925551066552705133917247145957330380323586843102177730490081454133680823876560003976409396921122662640236753306615064488739352766301675391789512934853887565380565119142655273621900767437565458758896920486439452903268840242986489435774228896448302041504056001713733728927361520454598119173359604857691397520343550516234971006648351367739423028434216562991910308215542762619433680014734692273205194434605306426556380286981462852939792846246853816958544078106665506551441759317282209794395519563153941392880946670449011403285325378254597048779776842609462419076478730615442493185088295068106376741809304107432697569399988202567712042825063646341401618159235251594875017332550601551169281908257486174599949506913867298757587392126095283859188559694974849192591388282566994062490666057512591150991214860333793848922684923466429898185046386053485364722109821434656288342303405437306165281801739982996568893572819054304829984733964030677391572329884702103482642082421313961699102139888511873055926621880972077030593304563390839438946941747723911245013341957196840972075209739804530090541853591958157589064705776417955104382147608664832767584316427179488720062291661619767083119719053446963259701336642325722902023714205841144602909989251999612863180225729728053105711138403588806141344523484811640754083351764885616263650265245382911299549869014609053677382478216460594016072729737334220142746562525292931618085966678140317515359373516912343204671775540914035386594493944931102366722295989838518944628433510617850054052306079858861808975601519142985847780153523674414840620324862752627491239928539588881102939763938728249045644725046763786316373777507882113157462923827073378268967156700938066548580372741805437087646148253434624468031778415495191745358097234869183882465258127918299774259398709425293476217296082167144967676068866367066888117678540359480140925720951986322334029224088426998586627776972118035206620287782447100248707208809283195851294674538217877024204793233511473648361613109580568645036487935603355717154345640499482854877020572851880936764878881008903092276669815098741417016355864996673745976422806092056940416258560305508499570237995092213223930651913800268266837617475163958138892152444335623686265524025120261605847859282836645993342185225349270101592964222393390653)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1393942807270304069228181712456515341686944,2792897917423807338945261934753,28632355569826340673703,297428959602000800630118568,10142403232972954777644638879226028,2265004514635331771659915915425040486930608,1125551385754123657094606488380885407597321533097547958,3723874771756413842449961326775,10201415859687953944376747136013281606034132127980070410427,48111000214426741708988,6277760303013239829978269140745076306446431153104684751333,64474616915991932552030775886037522920,374179864452100016884682496188374449571794129405647350,3060342538067312797528396536313,1267796893092868020350610971130,22879518789250362535471986112010747,92083558909,10142403232972954777644638879226366,309517775202462680950512127]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 36326680928407902844179083337765495584822264565076016991454938504767557025807412274560255341461071432766471302826066221638118757360430199121157699436447164967120517222572677383940826005152549927428577406731599392382804408756865752218756916600318351709418865356686165939516763536285225904110107676211174774878490957423348714303291522143451075041400121516312089357965846622043025202712626760862759599101923053162119785597313564403354635088464743811050677428384247868871881358825767767443272382163867301807326201559038845583758369970882159259852472415683131058961031115469171743053018414019273469092072366011349436883800269646226014214812245395314434833915402414867818445215705080954765993487630930329311809486853447426201117576559983426811472303204181370944339933159574058224742016174401675806394497327468781364509134755351012377810958627016397941188000040953454690367255582312001899275989203814155886443841153932376389641271492873977384863632925184564421989155827455349392350687944206693321373022754011072062114202830291398912853694953838634794216712752185003487988011922656243499262089825895076443656457790192222077168102737924300565309122229180565495019377529898928485406791618292068570910940736546344156905715893996855752424500009637287968107180075079643554315202307538002148907320290321537898291788376872773440945828633619159604802204761666165830423323105019415295062714138705612275602097379878438567800431320705902322405263064161599560135984463207438023560943785803460718239492841723289732945003806630215674803794069898176330463220160755423688500173353887706029117090396974476773922974132233656129973021347186546162245143564645010117224197420654565532457370175713729229614691756585044320492865644660294321315487221077815333754166517829427600130588930178039375913315633861295207202442673618137864264765341236069164866597107300299842491768233454227342818636716649497240155060962021118374784860680668132431767488632309375498824781874343432964290256753818222680782365684347740247482363128154587073470057990791063129499842825251814516683617251767123310939672222307775604323396442474213081087572641353497845315294530512663156437792848778719719553686574257127686599614554020653214403750338203369688656752097271478644725505100762912934108421109222060441082614772885309594117823346045626278163813435606565196289115822588210848485847081952731265850334766184763071915164175536760991642698433214452133678759741982275571768579764921504073202859968637307563627322591082573319938914480606503830432700409270237026795008351603620857674974513910527311323884939350715428240091188435330192557656777586022869797433212805372669504845284438230568927118961237530192050333817123440811111014853219623681493085479382956244604852586300730195227399654764054407892381488795945267410027666235442098345244)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [702421235050549459210682821827943744543369,101211413130,3060338910699450015104030743181,6277760303013239938872614726240280410927956253782963297072,64474616915991932552066811280126253873,6277760303013239829978269140497459277728640281318835526507,1731562723456584697078994972912877554047854,36003795828171786536899401776342104848374719213797110256319848290315803521,27747614034583590607737587694771075,3763492480381300654496773184388,10881479662347233724999715635956185221679429398008713985050845023287419441012356606384545242323874,423620571888540134046251738198329681502289295875891214361424018616745070345103934787909242688965257576434563799194575,66701727736095739259077213698451578055444629266545741035866976586698494165247326021439394955773494119687478436976558754644552162788211554868041286327295]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1464023832711397229151950670027362580703405081102906380880183143682521270032411454977370218996540942525291437260237161390298070659881494657626785452303766469826374025922513901765413578177913235250720985673061648034595514120517687025434805333369602213188577539555915535651697069321839957471885512576817892953693397237201773660456417731536572001851595983114029230101295820684439818234433093304257391906093593735067083398262556439421648666159144603741094656750728031192930055275026190341390328492288984125666820215855160210035854687872684802490493447170476438905835544350061127619618246779684476062296827394691685152965534739802208452080229984191529504830200705982735033106837315169789122320986117276584497042662640462809645906426372461824681015503332740112937038355803484904205710017852836884972814060498822036809283805418262255223777859615371444020768852945302429999273084091069240011063695490458650943549297682176345814422493591343150354173238380015107876764404374469959388262115961337239188608575416917707867218219352577470818806096938230042908556456265421922606520326386141809193893596632477849767661546050737253283267511494484571639696696440472149229947807839537961199245535597839426089266507475075857945515755983137509300250427241071590380595114875852719571045668524403623879334398062230874173749886638060701901327043787103659173960342957017339638497585897745916134845009871794190506144147793144295458799218057050506292855801582351312671396965026453178742842877330039789146163129862045802218942971720603451649735015715471999193566690047372285712164450827954242986240241185300462991430085636496418836334237903191045768629577876364068038864936344282326486329752484739888681210254410201765512991595014638866717498424561704943741717681828253070222431177862490792504984909222261978084425855129106704003418897353269761096969945934369157804732349906514820773219651549701897552343770584605280318523983319832519768715500040387741383320210595599868421382689802394186668255204898822378223009812684563555324837286322651711625587391892852994568471933654461708610049416322035059150046337204343386054578133947387537955668360580882281669068446679879805696371643078973480301653503792901829930815904182462202224093116246656215585556163559818159078060638995840612257026158379298581221012355152320505243455375640278163352158250260734622339928980120996100657780941673889625839466409462570386408002952176308695656317775278040100655294442614431328206630707805038692443203039230839887859111512243649830825349845840708223074374421825271338519756092015471361225476050095883850478980532307463448353019400707732881422405223991407424761016112176131500835013613541585269233730296812901560062796590471399562369743751014555895296522991528402402892248496295404425750919284559827307972)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [766328161988920877682894182189631259488359403166538863,17526121473371511968435389931461746,30830500659705648536647471449644149,80426164181598482944836694404403698849,30587111733576772667576096450288808,2060180081139792081243101994153,295010370201167567220513962,14273173885167586723653123220697379371403975852,57370764104584937269866429005568707220218338483440,123321060204446070283443451,2828579462211575058,15659882298307534504259040665017624,1050916911413127763221627434821636009663769,680629208458792918860629032864177065434397,165508683246398600224103450845266484515,2535602254865354096371150134565,6277760303013239829974279184642527508618573760456772722042,23854902472940501815383476564853854353134825442185486602064395985792540030,18957914756819601725734960344874457648193478020,51427412402284461356237003862098290791289358042911878867492337,3451228645369694544199413549396625414711279857856810008246597685091834,658573106877919470024800745147231134370226332922158591]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 290284724527797485737304974824743129460584337169762202926574640698824911442869941511499290373341782571798924993956779778550720964187893765012730583356267035864548514107667653025872939449360002071972422411624756151676665549553846890318376050494412122669086508524635301251818953815765827165104867167448935358213293868509331057105433032840221105014278685456138786423565687309781305772863879755757675528150359639907642025739122694470653628761695199267126217267696804661157920546142133247774723003883012135916101836360199540685919175034387737791618682234214316592072446012768145030631785119733729948316608263880251492310529908273575118472714482935986718035494422378935479113739969805527840135842195604535173697014969068145783464526954603474333851175016957717034476248385313794053333638611421285730287415043542979853995956781834892009634320345174616083692152633019285053162589743150729102289848827279417036460144733629631455336759865166892633704490856738465478214424976352208302290648989881242611354788274895333267486723680214464757954381251283272321368770558761089262141982316854432358610427479396273847745359152321515945697625475305888578386542355972906379569057016960872442226567493236186554937028888951027653807608228024964075379766872769009639264049304071908070239682292629473056476590848374480983907007999096803311109716994641015006552399410644387196941808086964738540924611588911083380772305003116842674626015969277065527557355169785997361391113080837574707355821608194695026950842621762655597567860787271368620795324946297180320971520468994624731392601981329379984465036412722762201982370406813593697640165471101842108587747161246257577637360032080615271395460288126117942637119504373549155549453878247874429065719024836876446765334225522269929322323900851802312377803679309142916180055848621471059190732219021101826832727696664051968332864793057200266784003364533697301931403781512425812473200758406361285067480817779467970933649474524831016376921893563487167314343924724339137987195313745956637936346647691140649100340059544377745328396802823035502801690729652745195947172749150810875488121781213578929304533444577524403960894154769006143301360067241551824922015892259877640281799913002334973123022939099209131033850998078250832492259288492250708088819807654361923928882190149339172475947193633169268273572680478974356012052128118704855552249486836515877898491394705435437839585503260343043599821817672771625456205768315676370567817889184973098327106813934750576559148857606743657595060641363737904289503367895014305993649480150885114872534508534538195111534931881410236967595702865696535426091589173075096492110957058281591025227511268268650688587524618701244754237700133119201622357510243493949416422691108885281267675992551558665548170331578799081690006263210395124549600561559129455669461448187733839812813830751504)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [77586734622,116061749127895801091595809,2069058369969865420996592393442490105896485,116066324010511268015775271,766328161988920877682407127031558533766915736069119535,3367345621852282959114673987120,2069142770024421090913625308029947656937009,252580904514252299758393895815964401205,1938474340153017067907922040321053486095927,102284041784,3525793482629349026009961340473,33913218945533364501317733648571964,2139382856949660222580737711677,83086567383549648681295303699893722698,696981374102832885625458337764297018187339,5709671416650406999043754702911077977400057420,696978715159736629234064565714914112052828,2139420335421424096917827362453,27585275527174011304745961651838615,3070322219674024808780246228632,1393962083753669601218662780460876859875170,85080409377227022490488878101558861667,421293362767394060106554206871275792780804452234615840482674253823]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 16687952532409893063790367003865910002843905538769276488640268262755897563057995457411851131118356604742323022767123501461432898581783443699653850707341574556528436726963427758605648331251724649597938894826297876271988349314031815284683497394575640753841130715702338094218523530863983867797722799609721634064030086658787719856497170485607371229495354084975021200354389949153592585131887364552069470255178214210394613643403458609872734851049167919107944705870859891511614162648931150239710826338991870836135774018743458034734781571368495743845771708089561452214585181240235303587403102213397420477092633855931353565414852789525845439326906722860277030453912578057530178815439689166553847328998171375983058963803137450853358706100249634002783475952117814430554941123894251484706875563535303195136345277263645494820809163931013735281439728995003915143085362250043952430228688480604960449718235529927143155386165218150907422162379342130618929044445791290830951748795068724467351142983297100267648028662962330378529636215301434017055766100613791738975783922864227241585304198660265835211827582692458236293505741719601440600111669466918693281685434449959708332657580952584842853645415115885657839678948258136979486606709830720083933556897876708104944431664058884942809770379558173231004170989382200759373311948489092187516311942849000315147744399547039473280306340010855910347456270200712952985826840131329327074540439118092701606746365801830503482466584668546489447029993049549231398814620809510232293318612738825909354033562664233317707755752138346232228514629256658639223101041930737650142106535140864369676215194452033395694029734324421636793589571245764518306152305788995365728456545945581907351721515073026536781265422958795224556620199553404720502073528450949634447934484804514653402046887941570659217719301898597441298866876165885676258789326359566453643151857836505982528173908147876016074485457486842315418292431535619832842367485727430635767620324879878837055028942800233248946907221832480995861000659344300323312020020754646372964614249825229927858556105320575292821834218488044725491188883464727633153583309189885983807277891064402033961319046672423167940672157035737528139361745287990951526526300579081232268921413125768507923181669145893483446631875949090995235019921775109622372890827915422652612091045537463461885454044963363752537608887357980194624888640263023719753656385680484453393665834895058787917593953178239646246229717937815228058068152137073695512843425707773808206037004144761300513625432382186573969060453895832747526186559859033472107121930254782349986862004932709313147025468594846582076874582819099204996310460681170006768328184078995088120605647607236214403619231831477860679575166293718307323065065113367609983402787647860471113903120545934885811792430921255478412324940346883698153265396000452386813)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [61149761787264295569414107316995104772,3050435382119944667201675075589,3377251552491285059775043870728,3367308141019678094922330284041,848831030239242,149556000185674586806270345478002352141,2139420333945648542224044269583,85080734083956032764054125557593022482,3773383902139147591971316113427,15209750755610618471158044712164013169061863451,1546306885697102685923231683514585120645150,93545918211538193076465713748968989106217737691171,301046291355035431272226860,170157492379851882101565449522504835153,1020759522671407790802839819305131603419834991331909748,1050916911413127763221628587760735218966645,2069121502376488532259658396724028643090551,51428123614917644714732757708413834080165404425469657552134274,696981373615886674737194277122192337674374,696981373615926292446557195837770306822280,766338758723361425666310751202433053706512320044376309,78433863720403438731598630887294116087,421292358063236640080517174473784480576577693243849171295604613439,424454711451969,2535602254717563883004603638092,2535534550886808491091391619405,3260977809439727950,766328162568811046863618737785476160495533633768169971,3065353288974816840094479595388085552955056694016862364159]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2168746338791801768429705845113456072402547468008676735421929503304318438171304499955827982672650601305062569007682954583459035943895722013158945192534716277663128296909348441944124794370906071867048137968642753890818020147507997700643223582256187086704325519872544312273882242208063447622673944123953705592467562726283550232171488660652517841049436744451120284585927294055548837762706509227901953962554007717119066745287714335213318432228430825147894444239315923204581530333771435026060218531068749238099024579380324611458847026353442569786048197713355303852572682565575350092876641502466103429140010823799917256025391215428856453632975480663889471140105259135424395318901798736754724515135109929511908019199181321866265697321918729953384417191922599809047408744326534380357294989307572555654767367825817948932437775225820835372628311723815346643495717608858733950360921565820332426034765623306930326264111315195696508072210899235239797110383722948702725149144601904912570813377021525693968188703181084556334307588777893613451187887622004147781678502111594215561789096823144821089832401721673273836393855982797924552679126027033087727083752442254135150147959059232928243593277703176237414909722566999340695377335518437102126865005706013820310186263287345625025161295074816027493963769351438034229290353027263534158889871722274410292747269472017362921115963484687021984994702226816928922363230207462245462221464455230606502064457811591898063130155179435145578823189024623489939393464967817232733166232727566912790591525380294655404330276669786652898885135340735124632656089915403607643341536473688152377036733684153890289512622138411004524359587449145949061289057927504601588552566192271115772373460917369048169590180595051642002545618522194321708770448076087221072201535809039903509484017119653340579359135822335758726937434848101698475592820194791983697789429688734448109537573508950674631554975774905193266881094742414735276597136576249781578264021822249606793738067791054229662211451461083123820733273689199317889215198870386175057122338706399159559278219167284929132661503113537158472957118859728179365391881597713365417349108789921058861634444716292794507284228296652089118998786538293307956480177247099946344449969701216584227423831443157172764064385339552661439545925591256135191606116171183314936069057211607587322840469318631012469687029978963561510068145772189185675098024930878909004210409474637101848613009862859022418427043962543302029990074898518431185389683009898857561718500288151552805072476837182501187500237232780817553003328720691075940496360210831967727153835920200993538622203903887191477771463963311631868397627766253458796794877980252369681158430110855578693363368792854147702083567000713837375279650889742760840834399943375382404137983633741304585960678342679934374927623086893962427732233492995808427209530916)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [11419179469181908334529506072872164655330665047,2828597056546415192,354084893532762,1393924860339423216028747970967709513196125,23042055367066965459135936921477860,6277760308495030733947377387057346565956194531245562176334,5575817922198751982131930043616750952757470031,130083681978014916361472442862212772382078712030037,4732909005155857736981530164159711391139743584716231156584,287376532375406765173576178054016038670180773959967594,23855037318750375727813067150190776018190486997720010351439238582803768179,3477198974897431412,421293362767391063662822269192222315528788314939416594904198063103]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2679801201008346094751737021893285775374911616909296047983453493831845810664578844137415450271692784854352680414590720258007301791574672330029621671931494555932085825818566124221454061941742003966879737773748584362822835730797259116726152110132261217155611981881292116255749405729023882948779205757276380250681441955149714231108309303794210195548456699323359343765714375111574548394834703032487014040533244691448701277675220482451553969067509361593354888947393386572308996094822042493366339417349979127510045715373487281083334958676991812994141834762482956227499156569953961416850439763757515029276804887914710188561954745619313824996960619058409610836785217640537207243704365836550408569823268262001445729470531475614364882971386233277851691394224007184909009770399261743807832896086468268667500967556200287724330471675767561862760663334561984017484406345931533635255022640583081602042587679642113949064332201807591038498167643225652006406650091794408428114573987463830094188341821653931073307837089567152375361541190180835969047177948634706992095603762953053350254921674712759786371830396088082369063274278469260888741127144755510843066994072396579244106406630206293163868611162672645120307800053352893301217904199815950547109023151714480401707874255186449146463157467236244603135648789290753629848990464540887535368799285883113269405360368026505332237994158702250264843022487047794059135088010236712896389760054613803972019053968668447595433606662964895876593472794337013367442922245906231269263774777673817405800771941676562933169125341063343565633536760713039041133153693983319642215545868436565650601346799543134763266059297686769756960515134909065461613646486098873567578627332710548019447421025045816494181282530235035788352026323956002701219786962293018250968829100636408442494865377287288867090205142548243004441604605570232094100939882293083023568742446309753890949259258020629667290894981044539381026531063749064711565537073070255124014706239868657172323897560050907981427685159462737235784741963395142611111941808865237456621235709102617605896413658080378163304711581054099318636954833660850278262389208261032261554594956537871929348303374667453473463608902573276714525422855141600982321946703229485887722835418632901854116149364489515818501130892363503742400063156691557274716875068903565902916093835603637845612657552656688640080988882225983366041242838073331819665550480964125374579546875367095580236440634094245479550556583765832722067383065852307652664924181254519184735231980187296143847129811810636039749598869787359905205587652529710331092868347428035024212364196230443174766928919002660289301471714983879452067164122045748815905595554202655016556792762169893454845650327016255630880882135902463055881374520123404706308782073190385113694601766057416189)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [301050128710203330052006985,11106636888903509306117155723375535875317965903,83084620173192494978104123388816925777,295005647204103766478005330,257531455787389685208327283,110338155793,3763492480381300654490599138578,2535534550886808491091391620386,93545918282316925396020914149350907452025525675391,3060342537476944929570284119424,122967302034352671436524278845081789835,27585315118283906760632952316110221,10385792149421420763507960182351247,766326701111731647556664357899023719706045886480655775,2535534550886862565075661628835,309521759609033646270096807,83086567383549648681295244316870321580,2416724952245188803111183754669,1007348138265694382976806817480487347725756,28883389355890008649965688071529917,114096776647,95841592776,2535602256193555672083219654092,51427535058807914411701029826626194540530181060897048825046501,231609027673508897372589236166613210359682928746029787291165407014880352544240,1350323514615127781059406512420025899722231,1897362869031089989503305658413815269876079926230463041858425492656956039144023551]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4427544050675895698491830794094472759152446869385939448861176787620067355634177121741254585667071651480049826070219067755111121805418141102041043283196645504687794599808227813793428388397497735275200791250864412205326126614042034899067159382263323714920787629861148348772775894280301521064979059637414318743612961596945071666008590298949562593423417018833422582485017661291811096160230423412445838044488696422780271259691251140766070163226239138416044735340939963979036272787605891855477593521716645296329824717017984794017368687025390622219728877424969588704658492204133000795217295453707425440345623822674465246965967538636098763995042841851643399581037308193950852767248742587828061519708343387802314404756593991632063507062084492935226134100597404439618596727030749210661504350409339423638897748755283530255032601734823143550119947459091499061855798733164401702198900272681581910942168453737141579589481036017952911480895871032673432972763144956558454123661560225259224712659322323246336690484516348102514894092535585836176378983478102740042093215047615740539562828563082351307569670104243669950061985010850956253257980408736567182918265227560256147443737439446681157852292304156554067582834399935234449768918209254379134639024257805300461326390154595372750531504541000263953996682683300150912749441247932064110151524052639114972029823275946708643423940631534551334169137399846441419174188408709756175404707804147914950380427764102233887930993194801912484391185673006957317283635785339911026608370265916996996280929396292411240963125877763542265739506962205822217969427207808633276102562564198892320071166683231712110780399116300994187568000324262606206760165156880609504097462681452822068738836770543827352549582265373210514337242447415231843179404235980132497027834299063170726240469107868054196792542267780408571018181991446606238104103362727126482670514231538312470515339986822668815040912320239558655704237774941207615139229199334546112843092376480200062963343010080699947002012809740791296325230089403292933131669708321348355033656452083294128431756169466007027663235911252086912865570160125233082153440559453174306658840628152506255442120095598613870794615437508263700301722133132368934022924466401468312540198589409439360594118901500886092996264780076768101749273520707724560780105683002572789738996158548262139578887515058329902324898698796484438581601729833397790579516438693580181699434118242252296985012822218808348416814289309075523315264775415143347249852146002521068620187731618172477502042666357841583903723536664939865809622998167307625218079113879185064690405565027702864258919051126228060478858864352970123949777139114820132206904923599360978590690088176805496646340695999101518628921019958177384055516142540029923847273159849922364722172403000421696372512488653670047599911867543930242833900162480370098083476352656650487113336516)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11419179460540060261367919708387189524021814974,23042055367062242498177916463359679,1938453072505084509250413354152988680791744,33913218945529822276062633328780995,302259497341747719458072268,74902382286,65286421910163812321339088,30830530399284500837729461193287380,2535534550886862534286916331222,77376122936265260881422040,1862083604882280523739175847669665714677466,6277847111461776728264398258510616084153526912851558705078,742380726865861112736139037973927667914024015165171661,2179039251644037018878028163022,199041177130131318326525957955850545026776931750423101297750267697637333018599,2535534550886592298490415949800,170159439808145728939266529324756150254,15543189193411286171611894920474051491675278636123787937904576304994333267372880046079]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 992674211998789826249617073511390821472321351923365856789019223258492783343553286329097113974720545262865243057217568609521889004935209747118328275330450184538183223837734362082881506657143824105004110762842057291769744971640725758547532124575721862798514847878580249302331295423894033249184577776844415763826463560242075672613522593255698407841171475451152204753905588513020425591742759841422901754322998727626335394942857113730846807991601854428644631053363674787692438313480941385736231998538302140727594012769985935342587152760720002118409875692625585331877743978147986614685002965655540159635026672038794407141010073301767424585332425435683574528300151971748376635029140185839282700923806557470809244898024095325686346425377196857885480340978670403579861048726970429683307002022511441748126806763714882780147088613954699490249831433258744849671818550624461420506325944488661941475547608091149451969064950624609506549294591578675998485417388966463248817104220582583092494772492589251621995124728465717899482746131659430885440592030140748270692586009019676937562868044253707315468912094490461655126793738734485894609184405802372037878308805028275532167719110430799571890455311225560662861265288437183052195344518759219594334912122895016069694981677706417235963431626687630650524452300227852381069551564875955914502685171025744469096842874896167868673321974505447372861660745089725095321182220270443494626980634365326328850309599115548044572289123514824849622246713600757088720925237189623806501188623185900658255557387858990445441798510377784403088309562934418603863707915796765421323802092373153290712957228609187864650574808704311701890903552299260201001272050952054125125265750285740393255558589146837293170688184828094147072437063806173342895566906488026762532748295142315064674325193152107900532698701846289894649067926284658079769778497841153706311024225638838422983836517352024614021818792588319715960120961689928414399455728174981467380764394022829089598083253049062080188306045160900639286631725666675521468770847234179892422960379010164353554569481935823742009850436885920542266535450589638236116816369351959366636198757679837685966981213403696006259363947848283758965552023663992041130951060068031852090055610035468463473989744955093367395159992841178818123688580265423301795117779633165422442080785961576792360659489538210670274806979768668769024300884124413226772048887070343621274500357187937252137481434990657491024747361248369468022111813138795119663024290107344157694869708281237164810668304606968233451498434631192759146521721960510836149695872844286186054391590717561749402176470524634184692532905265711855209400275511675797745997278348417730947201990507857821816544096454322197922970635417548504782228845100585374856652455613377439737401801753631917779908343349860029912587745)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [420053980293206,16950243347468194056277169904536268709170915461,1393942805241706574874013636251335421765806,454573966370951908428523695,1007348135993698094045432646920299457685691,67601989059053925473968234274017361695371667450070,264782796933714012692949209,301058541308290038167742723,109798992135,899408565119240,807049588386057,2535602256193303477104378423564,93545918140744171389258421233896362355955022866849,2535544221702853196257898047914,24989741192332542303904582723053998,2169104299258444046903465126319,379621155220089734597257650,2169104299258371978308670532019,15542840857331733489767939253519905577477888612970365138585126555719731504159643806185,130078820045297199034906254483153017204105137367537,15659882301934459951448286034930163,85378710685027619918390392626064586852063044921714704558598655]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 102847317378684544995430256056517304297600000138818627275154499703298403715431088320784520818820380371293894778240266996181354482050871453742081300956226683917525336987843573228116351350211096398212173747845031313642319194972153671262642718552801422447456515054784515784531300084276862396301163588663879443158407792846382262482493659809776045138804966857219510623116084637659733189358494518667950068958412225776206088167099280012077986804724660699201733685343371444116389636229277890650265511274412866846947369331782330073620915766884008472876707395570378813482267158164140303947932642540833164365065085388381998837690055300369707577941586899843919170172865857743769339033090609292523734793470205684970948897227496880491529884609422372374090477205826758675093023419099860228133610354743777807406382457666132178076531773815897331380857776036013650268613419884120461528082213749253644519157657830162092585306486593016050569096266933995073665782182829570581571281028227914875474699625589737546202623077239043476430212810286818106831404518955874513948002770773878398828649193372953922296942465669038409642823913896106766517952620475493469381784593373449538303438413517957044220827764758701491754134965366647530766521009977864935375208030919307940737219009547171334612873649380123744177200694202133582753501410615845835586832127008335498179049743488906094658829725539673884123625289161725636451826271881349916951796614847446742490120904514074349740332404892032869465631659156068235958806319222216828095702660696207186149172911668022942352260675238082419010155483536890487855349283433442133604625725344284553222711046988281502333156569898327198115455078972658514911187443860504692293392947391898586316606669930921239457548730736693978415526942160445392292349907589877721674207327855262973440103814698065434059543932499759868434052466916680019208892058177255479720825678172231038470537100185218812880949693560460904505267888020736082321333848171314688787820909391309102588622937259573345156055814348400027252428969958660479426699588627926958389874052108043844771465974172981792340220992543018406792107939824805385502549360356926978360946060339624325147298969782207658883326002697222737063253338082207029539084278188651337279423809962867953507534674462865549249031170892213751466306655478373330604332559042645124148984711841735162874590930053713477871685421311189908230832268089043689846810381667933687726066839639372989631040113774128401875660829313406654810787096080243827955294801228836648379356915367244533336352557076911288574995806925360914891722058007241826049349879461754311443271260205889060050578701537514526846738329545803115086795056745605553101302018988390912036487790462892794480650574267705379227945838756288894098201927971340506799725538678910592476192594373777330461299029326535531725730368426874420914787486789456612566921349592212)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11419179476492662311312689908866830138614131280,309521760131563365849475695,79197350513,8519255838524573899576574707509893,4100208535433947140316132420247,11419179477821890505216372642243130081109256945,4110067324164306460788136749811,265995560126506514535852790,77833928160095490973731118445965121340983763938045,301053965957243035391929088,152341183463883870201981699,257529832185680823421381380,11419179477821890307097605781374320431685872537,257528946796050270118652827,3260977809439730588,3387146615047827863366995225502,2179035628555945056913924729760,15255103661925854578414432041372850054903835559,3477168184813300648,11419179477821890475505811699394003483530275819,424454711585773,2535534550886862534286111026159,2535534550886862565075659533297,6277664515827743619773271747556449540159807453907456240639]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 238728383094134469619804530038002374257170549030358551337279550278222672685209798720977160142316727287434322793541475878557522190284790854307279000862615274111230103774912035135458357128974280603049730516220016657306741467856549270112150596339943118891883635806917110962743679860345811816184543825094827984151511863613869707417660896247175178822790779472518093337519502338967964443929084342123746307871887814331947075238966925378988141545058110855628123822566707268255650552404151223883117780637283724972665324668812820209223639121949668891515476779582488201376225083935014372843143712667140978936406513756843630969797940663833674701442598746756518350698419993742278863185680218161396238540637380212680632475048533497993499386359345671130090222917793343960942027104977993276346181420664514492911766832554996421235995927111098979869921518556020743320236521513380535784012453090851595357500621176762937792657214159473464353960117867562142114879696862836062091795719036213448897066302969859226210245348340117670866335363319212767112973897454683520085140046308778436501802173381256865871259986314017639910914074162136257731280762088954089514332349268950960067871279510674782154450009076391599961175293799482762430127431763942042851230563552728658212565885290959936381064363469942473960349726836115576963468307236509520133410701442637541792854135066482146539287482059969950653482994708732527190083467882856924995986160485331493961915526533646973351194907503355790370270976425221148483692266974913491778579336666451181698205706179656237280943704572101590208333603579732632866133008633883816371160761217476675650440000951456634081733942059003637972781767165849032043106485163378251986945740574822123782797037449365459148071531717305531574089789999428419298314120414186540178568444435348787756318499775875604330357718269512613928446237703121437856303539504201685164542209122681045608317025421128423911435311481184856007323476663700213703039253403557495822909413999631554121884834152028454618944817945585039316294137957060866262443261530699234257728334781515033720301140047764606060193422034374976253804921040654474683104037970159981162524793511241811518778002296235831884893693034997250308508388739934886216463020957447317934496994314112667279548919465190895560398445121038414209493895625156709664430222171898795217305872082351612003716528279637195833485886610449854158353629423097641396638622485551144762918158593276199093779789222064589122824705781482597635328759986668310068882683199185635169658292507471183216014223471168598605403749518575194658465795133748938248241329051004712563986286977121072889698170563976085540803169583840708380891279104204425812785421310165141464521675700341166742726257163003185471801585458612627588743365572477715803456127582946556118122640521524837336531145986167384179684)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [141578522563030262310617813548628323337,3387146615343029811741876497418,205376111180566860277685835362585947177,2535602259292608720450916494401,128285755787735323986695353064148577351,38771990615142521228071333142051884287372664725615282234207313,61151628056168058066802814175645674579,3525801946881099899862286216361,2069153403848387370242970009958240874540202,3495195780149554378,23041778062448813420871201564536017,301054261321358380522319151,2612397857966009651,301054261105148214207884743,2069153403848387370242970010011019580157385,890612472098251,3723878398533872666537685200333,265995560126506514535853519,27451655842929079561680,170159033842981755495672349277573787093,3333066186584501718,3367348039704012264768180727270,15165900681131732085848289168246221209690844649,766328162658014004389922449452459487270452342509153777,6277760298263225704177653516741702592260824837482241764851,93545918211536198260639030889537145171267377343999]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 473061866291093867067956597173802137367255182289881784260769315381120485254723218120305982428292841629063830923487858632912618082550101767997606248166562334489430138681781600792691344785167716561409103204287083469209755214354709859757326246181003494038791828555313569241689104389540439169983611402853723048124042190661462308620524652170275200227902108041663293115327101255871596597529337243400601769481320811659514065161662015832677981972151561245265140727501725870969550399679660232292370909491963889514996501699966962398519825363938137480850258987556752374677888002700981169480338001124608004579124131326811404719329073954650082093355674560511230362383187008103464331663302374263703505595183646711286432994083093178260744017426124751198030788195702596733599788595456440304782629091450740889512392445410078715327868116207727680874374853118560328400302389478930824073558944095337513344518276024229039423325124854862872117568091378124449107298417620178319020202567122718035466539542889825813209163328562005891968343433025764114698156444034910016079509333420165274968221845683000692836403141037769032433467233684669111058099253363484362414254927129378619005620220359664735464289394903193182337147319840859857484149175501603656640390005443342054687441227837872500818525387339399491715757661681673133533430048123130541095210270605392268813906188415637961003856483109378079980689044263525310332178154106166637947151308905285729190795582344114341954181503728356889738893721983167466171896075052164640396465736327777894680598102190471929223844894463048490824149926715420732030753577677677171830126902123939684073410768653402940003178267894379982253884880513136763604997319558029222763409880452286343344779906023116780964650476353946910239109585011977445093024017693322392026699239782719146106799438013319540510384008750680342971337365624767034149148373506335641887430693675331283339467910957053205082974551810071807342426839783058331532249540249369186386828258228212825203572874926428961040820247134936773365853551178600328807429619418795402708716566918376950753954036185578664704231221252895469282525977385333675476315104751771970373766973441977795107318474433540279906627017142257976915363580555310026431263336545338081988187056132118177648439520499657618923396376710109417575360660340198626854930593891785342647069199613786941091162758746853849802151848980920045924620000008752169300951718942005841441224170834641824733910557932620404005518902934993105287238141514199547081174458433681814108663428200657039858841225577398755301842858595619724822881381680843053945963729709681987657883261770591570816068663835819994489019586471325403195676168899905094530721824264409113006105753700667020736856083104167305506671068797199096140575107494571661275120838215195580613472396872219440775698522106641226737594913743552629452122576617170960429043474999038781317619436526063198520699992386410854920133)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3050424500311774540058531081735,2535528505667198399594553028173,37783417958417406111317,4090301396164705704361229626967,421299188015803392520149482393007826421322956423932504083930459772,124604121355442716404077644044694189434958868917920,1911606726310340855394103799510,2535528505667036074293287661275,93544490871244147847445294082671321624117380394735,577747679464587979483566169998869536564472917745348347,2535534550886862565073241911036,93545918282332879052984005777032255551319604113330,3763488850061724641895154331571,16949922182065448786193322313155798035465121726,71515020816636529127684663270691420663060405417255632476745669,2535573241235979182022773747654,16949922182065448746521208927279249297042714569,340889143095242,1176157439169283351331696997933230613245907,4149729772638447439435330891732,301053965957243000759529430,301053965956981317797851097,3116838429963759578,205376111180566862639157307173560791008,2416724952245188792127878475745,301054999191130129560121315,421299188015887211100195387545546705427731349714362251775266926577,1881896163891229703952548638708,70525929308083169096213872332473158001723058827255,6277679483068643269417695671006758904872424919020452720639]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 129230211735170992847618635810811040140659191201340539912837976674779112686133697879694511178287915733927068292993946338475574231594137673239405484509802787958591194739916677341824669895524299738752440566801059645322423908427140235193966516450681472997562882839304317432361839159543745376773293652838543761075788789548698801566226495936605158463905125818853780796086121743816279447968982450719773968537530619705002345443898710935216263062342011370955716859564127170411711742265717607814686663295036645658645535960083533708890495339283528555477998202849264235053716401781541963706538636931578683091695024251319325565954504148353126437115509018360833308176508552139343501982359170669807761218601379227239282622362339449247573940631865005096737019782036604851648272787932903706583044478129750128081040724560566819968465562049017011768751727080125796987230185452771186351243308986952600865547173100594189269369371719755069200986876469077349591511388300602719062788365012437008138946092868400260970600339916179266646827444743882229675181447266883493424196285909217967186908635101483321767294426646654806287135992182703348537343370927069394757649186040520391201014511542349729422493848031286307164473825649777023740283518493661176933793424477767544499902990742247223150516299473408988542826156941038605898150521678244729841213532886117042400158849933151597278335785961339376408022361354112856433191810323339893724805748704477467582326373656839277164912531737241680791127562924450278286240462796197183017796851810687882974419344809757981325753451106566387575590339220697873582782373125674291377317047638381666786125127948633486518365780586732511570733061451122880300089369675819768618310699292917160846033861237358605468000412058510043152490743531128078603408935248431064485468391598105315718071489753409972624197363041859571626752482905103917152934841805694011620386841068496278266792180142169300063494631653469866054831481428469132819019697745763064835409947312340160658677159870417486412090576165995442368430452759815444429318424552269838673731139465847206597369505491217193018057581812000326824702473797562708348484546378082180012515917172921453510842141771308219438423883904029365751458751717155223106601398541879562369528400148487920648231398564342229752122250049740271998197170776786794179513381061402067893556957355792481043013361082234756257511064999586331943386682165460109660283289424176609694438568134125355367679470662718417306687242817466206690153897107610581564329347664830052551435191528869769006827083990007172602141075645101837525905803083114195675282110001041333089207697607834946801691023076522524175110916093440694666214302974741955852483798922025321633265872847895854988503633031071746655274124423935058344825413522349317573016419492925222535002781313826523200786994680876408991803160643204741642189)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [22717259502746495952166607808376923,3050504298417934283138130391191,82955776152,990979354837798185186373858031381460037788,301053965956963724537147551,309521760131528175302455456,3060342538067312797524101574869,93547211758222830281532092257048935276796979622149,302259202013680962824384789,2074566019273499508717020329301094371045658,2179001774795802811204803113244,146232362011378327040036933993992958242,17525992698588926757256427866861862,116066324010511269089521985,3723874771756413842449961333076,421293362203354872718471657405219508880918687625558264606338756996,11419179463865158838452479006485765150408585608,2535573241236033225218302423477,3451235227187547055875192943572546934647966763593406237140495896850898,3451261556666829261961754640611634572640946732302350797648768140489198,51428099089004142994164872475547601393126343228846358278582776,3451276366207918748524708691465457671783241076525917988499510982226431]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 339683495398391030284850869481684556856292461655009872994116397728743396071573412645837549288826132268300220145068160614770000085641565799891296404716840264963438757210214128873888715662260046212621051504760124155741222091172905826757252544144944102405294838421215143755343100998951905934467825094640020421118823140366191391212875850079161742796626731004887265970168052863623250599333067164813793412232623857172518612109596819978230394872834463820358944200439415881429863225152868324616400666483089340875666406050979397645750128690481143400139421435601669164946881289780400824131444652131697439571294322693716018996942085648104730616076965111105122380052725653071842087821135962767475054412955164920853435661535092970892289154470207210448206624591667618876337864453466473179617041294516238612609419414591498110543103581512848010598136942676111455699284705323585819483684354955716982389004840517260635136137004204936226777350722407278287678328559815886970538038122009435807283628940801837323911449067639312841884053997881069136801702998420970415030830941661025476985961252959505538661796089225039711153302835504629373935378992672557515620503942947607674100317394466741637537686972913413418417577423115806633139679334329879758443056759984286735783087395915547151924480663067289220858583326285931350854253267486029253503983352860695172228607011228276881371513147347905734658446645018068248788190148630655844431013091623608909469591447105102027482571771016255626776818617593219114621292939373039168183998057600854905941358333111275414228212556113793364964333116630647952267158055223969787993720505634485537282832295159993804570041368926707929856853484480586552900049901207281507785014267514741243609873040495699886999136084087532750142395146811803235342160247990361984015388330144186892264486312322740879220313592856887425994266844978950821704422321758471281997909297617834050702592590941548626053895380222191471679182400797701313930443766314272067084345836281075855723257185021862460845162219121374476691007080113970786347445039464437483706412269122079870335956183388078198934281774315243525872459919954607494860142905173730540209320559319477587413151159708791323893296675272923302931784216543956411055573236833612941504821794529989879788688474611536268572775634633797883953845731226813294395126981996170373459060659235282085302729965120951415155899867172509698720081436569768374740578535996930668928158253938611651371813191265677102313833735864075375427119351005719582412073135543021671662740617686036075478636913813406383525975298540278143662688571530731327198042362426665673076893428869422695854887093968702148054666994159317588785187771230490291481205765471029807030155220900569476371788815159717681785915670007808367970449953237114752641578435298131192266255524102970621303830247736178101107622477286291844403642461226571672146677865137476)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93546631938847668485330412328373846419397824131607,2069121502376488509289034806377946588787224,1677081660623732617976895814541583284056605,2535534550886862565073241911838,1677081661029727478000186466346749789876777,93546631938847669377756434889047345073076880716412,128152630907758549033038466,19797810808792585648195718425260680,2416724952245188772324858180233,3763492480381300652296139322014,3387117599499919468162947166901,28558900489821015504082321543574200,1938453072910702956912580964302320869454522,28072063238211637343650178900243131,105505993404,658865095005653253226147265223776149844707,766334008843040091591195579483603233085796126180946739,4149729772638339300267447431991,102285488952,3773395996563116707419160851257,24990394841607100896449918491308859,128285755787665190349945828193715663679,2169104299258281860110059516736,302264220284761710151938881,2179022326682310212490449728322,146230333760530158627960756878281978695,696981374102783342633197795423546388788056,696981373615817339214514435456319727088474,3477198975971046235,146232362011378327040036933993992958833,2075229470086488460487884962472162691577992919798680158090018749616016228828230519,3763492480381300689674971231096,1197922217317520838487000810441636116575100,1897336631241318677134295717805293637199758692729934555287039517158291437676311440,362049774601199643810815437800103762447239711669829952050427999130,3773388742565441130877428773788,297423793991231607647450013,114095993758,2416730997464582655829437363104,85080409585204574687299987454724551585,3765460127175422882,85080734083956028188793187924586410917,2535602259293131164398385935271,2535602251470702774063119872936,2535602251470702804852938912681,115168031658,421299188015878224328010151360024801341424836554202859315757495224,2535602255455649906722876470205,22717170371062191611217722778858431,51428123608922930552407256345872382100308853622173753858601942,18760793853420856142762946073712170035800845689069944158104235501330320492291682382844,11419337390112333092231686547106072828749067263]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 239779268387282888879130931934504232308424073184012637691987717506659687024328723766749354351729185896793712155344957063086840192982346846659012717628163733229454036345676756295796168228805929184326456511849023324888235166740795171302605261935829774920556342134176820238044333910432537252202744655284465955006945570694533118913463350463284748267425610047537953495662578203678766072405344635483064682030737937870248073376575965601946852026588591294803525702453207400954515824398500773893720204736077864160947965410032587402589127563020979544465754609566499658276099708851744007966860534347247572309803717488747464221787406602277388470975080953541685210780932614205085885235674782993059613584148299968709196645056887829650146105105538745763466403954058471486778428004602524349537366276593579489351931749082584528233433026402471981059340633120563536256725114424010696690764439251501977562866871937486919711710697092032750790853843438768151276780128810348508882848786329112025687252085100142209938446165859192145868204353904070830058051364254472665460281553142036346855198156191801857799005568463783270463975824676074853432276958344750418374787749806437324408250414268125457686048141880297386202288455878894014347665551652208748422312455691625998701060427947111688290493823885299814278435038439313274888876919813985561717708418513269535062334367219553267834955001198426804843488158196332569667460231564328548893188196881425597452070349267692961408076782644972300478334264063034384303215379706716948539173340235637344847921918984082064335221128093157152217529696157938730305932716629620041340401832784320917893290139269422784129022718123731035172353261230807606795629832731138196888570613304537488597988156396605008333017840687373291766925332073008193517565986378946581768999595950212529621493719778885535736388028667027782239178538371515114290324957074266692437967722955784217234112945937723913264662167377821148277974963640127928938290821907538151139702219587362351907722045234135671427708053383334483149598885253313076465703720852544751078947396089027285637373738830622071740908252749421443582272678666386887566902608119639686205103080666382347376845356003428004093397622160528936938614254107308854915014102954570041985338207422094471947443409625170594016283886858121646711834735456566388790409494086158028933711772820586250510181120518777360637355751661334549402464342075809800072203986275083023780904748197901138046017137980321490603149930036157823736973504915628386813556852374214487340113685998394231830041037471421558939593698020439479643054812569173664243435270933070062591214177146719250989024660468269006648707711204888694544313672444858697073795471620537313898307211182073422288137634930064080909496631913010222703528454490321567603294702396496221650316475018110968319465531441216910845339603525470306277725588811733698807206185214855023257277241503274491771393546005448543576806735462371192755631016136269253336514444707809)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [490423798215758,1393942805647582584186772942005566208095318,295010370201160965587350615,2783029452564056233216267924658,17850630134390842466634918343259324,15659882297096542018619488893023421,696981374021673505213704561492348910580928,11419266594097615653145247392112064848950637761,459410703171527897864090819,19797860331229861206637737096131782,5263449588430076894474707109945265298449118411,265992165475120432149837004,23042055367062242444125924841895117,102316221435188319323662689181951932165292365722836,4017692511425803477,3333066190876325078,272040779556302252867957980,2228552016921553701824344241373,2179039252381924855598547612894,2179007819572186580167331525858,28485105885189549765862,2228535091960079097015898354920,295010370129103371549422825,3050424501787640197535750567147,27586246187015568027596031718470896,297424236767143568129864947,30506011840789485118556269551826165,696975387951878086046353748768245974447351,225978171321864623303853025025028175097,3397062224620361103849825514748,11151712112845178500474728578559920680766878975,2139417916241583265555371734272,257528208475795393709126914,3733774661308308962080656798980,46773494435282431077320760523440147451090840663301,2535573241235979182022773945609,112484988170,3733809719270985422684650353934,4209136384905228830898983679248,2476177510334664025955381097745,3060294170850303987673142146322,114094814483,3060299007143878265346250650900,499231972635926,3278961418137482520,3723878398533530322596187125019,3723878398533872686328894502172,28883349741809341813653422245819677,3525799527848742839138548593951,302259497341747723753043232,3837530919917466913,2416724952245224838518154736930,20284568798385837750768040214607141,2812787166336308824630218077478,297428516934245611226215719,20609364694138969386035817801266474,212691976938703279594927185695593116974,259950487946228248299058480,701496472122673,14020660530683201467700,85080409565408419114107496308547794234,93158356284,112485381437,3333035376366007615,3333035373681587521,3486193907448854429448966288706,302264220284761723036841283,17282534492557405067214088567960900,124972663165695978151328805160670423974511626728776,57997752392816078763337,31436747092978616153418,86177985868,424454709589325,3621331758381479246,265995117350574763652592976,27585869787966501295511519565198676,1862012943815701807340467303773,11419266594097534523479025130666259912869688678,1677057734519848114452920664716137634870641,3367337155829698741366789125490,2179039252381924824812222035320,680623226770473387791364998711780580308350,27747505070471805856702433655043455,3387121226720118195213126382976,420056664651137,420056664552834,3441161375343195523,112485840260,115707393413,309521760131525981647943047,411053227160635622212384136,24989077512598981494341385828578697,3050424501049680358193553356170,22717170371064847978428319687914893,4228943418449380394298445018511,111411967376,4233834503991014801,22717170371062191395060335170434451,3050435385071369669202605421974,302263924956589384564290967,302263924956459640847971736,91546695065,3080142315842685162934636459418,412262596206557360050550171,4288364540335078647493603505564,3773381483992360453135567828381,4486062474621891998,1238070616704713794514612794788,3050424501049698376993330574759,24989077542822864908524257444410792,4485992093530994089,90986728831200710692068980673379477735669957801396,3763488851094742327615075268022,297423793991231611942417847,111410460088,29517817271176411788729,420055054038458,102284441019,3773381488715303467134850053564,4594091650541499838,3109970156611273917578578933185,459410259945216385786688965,424454707361222,3495204576242578888,170159439827960024008608363600770086347,25476618072535452682366698172790223,35421784306438015858128,500952142950795666339925174442094353855957,261155133526665655663474134,3477198968454854103,26611551483382469358255067009431001,3426735308124878348801060877788,631625224876736602602591955867212171589086,771865216300511,205373595795310695959771766013528159728,696981374102783342633197795423551758415345,10385831787686507598857894107952629,277818063068333778743005314008912377337,2292417848774359043209575865181729194653183]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2814758270317258929616168770035094722846539324583580827311546795841160310781128938119882596337120785750034342322686923407917075031535138808133702325353161511437625066589695469024279030132725391742008312885597221100065710916946930053366557555398823310203192166069965761291696882095067951695112523082793296852231603489180250746882311652693958971777316167478296907235640800450870019706177304280456781979479731993472623594682388466845580580708683876335639920623383622398732792003557186767020069694242115227645792731079649151496137476845958426955728904590819137038173030659200291979578709675692690344880718696463343566287781626613738598833031011762680008574894957501640320749601494766210753588649809922505056886822774692487991047824565778093561085818069993442858238471234842837039391582839880431334195891701690216871765729218182011564109254766816962730371515763966080023717755208972166221555375562717794599279913847683108941147489955616724612230315062181829235366341669160108737172908575377657326967713407131267857738602689434979088157174175871682495271270260432360657346349868645806155030346487475452467391552058546602662028426176683861629881924268915576295007864398722436459044013096408046193217782920176497101510743669872346637769938490198782232140308333116594254091714222450442804107834867998850624477723071979645571855627524758391496099057929005639611132657424481668123218588256202658408801002858322994350919728472817762107759954946753462761499273795441548664707293643428049877788369353582516304798416595570227658593163766660039326757929537561444074298750068489114900634328261365596772116588634875300808534341267469802831133639003378472252752180319518908474525558676343292685989130344074371767147987867727492480159106988801302904741285345038703932818342193038475233341636963757683638448298881471954788210067723261128432333379207777392081634451471952187819303094045653833537315161231974023277409039385127308880929889057166283954890457807952251303437150629990937392493171768810353313869147996937984024297640250830148136970397267329626586474819756424398831412106493165327174351969046062460194634196278823689139029705218347585216051810251887679112452691522545975140489855982637872551160606398627348058713293888245172177373559812153236551154554902442669773337288806584063499133870416499358454455899687295397387757498859966895549897526100229543997269209178444205734236801228491913602938080039091033272948272441402163579543476045346275141921397492542448660367456145384205232426162622934056074898718606938854766184520241055382980814340895545708281931212246887189072866081041985699683564605194606415426807826580604563437422135810996437659368952163668959729767361212612617121450037197370793993835697572236785025836644140293382345782634251042674041675514564315446900343845317134085062949408590432096828146323941686938084552314123595472292679091453765573621748586686741035260091406481615663128497461986870173445335558565874464450984183506454754252168893779827122403429718364323106681415869650191963827914809759504286071515593022468484303705464975436869987302352241928547706400286356570482164930163329477932342597718510330632082939485591305076308704387573631431467952081627667187313363637828139202210109262871723049485697408863208810955086508980406603923629011547562698124552750875282200)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [253228318989209750445144801313756427777,3733767407458171298338078078473,85080571874225819489404729243267118604,2436492093598800619552056555023,459410703171492704633402898,2069001871613152124565949701737520034362900,85080734133473633892297092431633593881,3441161349841499674,28189993903246584493596,93546631938847002816369894104833712942834519520797,85080734143412217483144067690113283614,265994379336696616186164767,27585275496949537648837711522051616,3367319021352090692770685662754,37487801590909165712931,5709649634588562466685457512686467351556273700,3179184781838709303914417501733,20771415994624026368238324829500966,146232848957602510536183846089902143021,109671452055489741690255183932992140849,58588048203174784415283,33913100087572523981766689873868340,30911422324189375053318440138454582,15741031743762769914179833382975031,5174284731890825075647195575936380378104346173,631625222361400860412625312357990850508350,31731876996959236306496,560818309379649,552017921390146,551978998249028,560818310428229,552017922438726,38655735367,2720490848776894026,265984933216461651157071437,3441066791841642063,265984932693971523392583252,2792548443888694871,2792548452478629466,297422908439403290253014619,229723062540984056469468764,297423793991205219368384093,261155133526670053709985374,261155133346521670568654431,261155133526670056931210848,222465965343991384744146529,261151591571659518334744162,538792911582820,538783247906406,393639659976296,3332778084201674347,3332782485469410926,393668919441007,393664624473712,3332927621004801651,2684330109825726070,3332782485469935223,2684259734639097466,2684468648290825852,309517479838120816289789567,223669134248026608568678020,3332804476238837383,3332927624226027145,3332927624226485900,3332782482248185486,3332804476239361679,3332927621541672594,3332927621541148308,3332927617783051927,3332927621542065818,3332804475701966493,3332804476239754912,3332927624225502883,3332927621004277414,3332927624226420393,3333026603089933994,543220754495147,309521317409705596817258156,37783111678449780799149,297431763849446150641563310,309521317409705588227323567,297429992097112816213440178,280501489100014571170838195,280502669871779273676961460,37487801487529836525239,4215815705018676920,3909388385118860987,3909388382434506429,3909388385120433856,3909388381899208387,3909388385120827078,3909388381897635528,3909335605878339275,3909335602118276814,3909335605877946065,3909313611885721300,3909313615108519639,3909388382436079322,3909388378676410077,3909313615106946784,3909335605876373219,3909335605339502310,3909388385120892649,4450046872281364202,4017688096197523179,3909388382436472558,2436560992923785840925771282160,2468130936211650291,4197792511221315316,4197862859295962870,3909335605341075191,3909309213839210234,2416724952242900697401803421437,2535567196015630295672784434944,3549021244724885251,4341982445418329861,3765220415117735688,3765328172625966858,3765328167257257740,3585294136009570061,2535528502123531807892299986705,309517775202445088764475154,2535528505667036074292213593876,3765455728054515477,35421513947490841573143,3765446930887620376,3765328172626097945,4341929662417876763,297427631382417280946878236,280502669871783687829600029,297428514592096689406621473,297428516934219210062247714,297428516934245598341314339,268413411711666180753930020,268409573888082166671750949,36159041524848068867878,302259497161586142177212199,28042438072833595488040,309513052259448694551623465,309513052259431098070611754,309513052187373504032683819,229723652944902799149250348,262354761052221473750300465,180149428415662013641701173,180151495297745374243895096,180151495297745367801313083,262354761052225871796811584,22286297262096659560259,22286297134553310738246,223669134067878225427347275,262351219097215336421570384,4143749286165002066,37487801487528225912661,22286297262105249494872,295010370147111172987041625,295010370038993982719670106,285338963446048150155310939,285337192450530682981463900,2684468656880760670,2684330103383275360,2684437870555182946,921985394720151760031265404153614967593802232123799395,22876593072456439084902,285334240503047353600980839,285338963446061344294844264,265987294922175630145369961,265991427100947726281357162,265991426992848141084931947,2535513995013696441138833274735,280497946928769681029609328,238187018189007069913593715,4143749314888054644,302263924956694953518249845,4143678937552435062,180151495297674999057135481,21253117435791278913403,22876592953709183285118,22876593072465030002561,268414002007485336626476930,302264220284744117965895555,227301668694507496554772356,265991427100947728428840837,22286297262105250477960,37487225026768942118795,37487225026767331506062,543190959208336,4450033669553010577,543181831354259,560817237669780,543220756658069,543190958159767,4450046854564624280,538792912631706,2720363305428072349,2720497454436595615,2720497445846661025,2720501866173314978,2720490857367812005,2720490857366828968,490422724474793,2720497470007883691,354083282630572,393640733783982,295005647204097169408276399,309521317409670403855234992,282922587888613968110073777,290176585581998174660507572,4197618754828646327,4197862859294914489,4197814501990741946,4197814501453871035,4197814485347743676,4341982445417281470,4594162026265917376,4594091672016533442,4233830075610838979,4197722126369961924,4197744124655581125,3188915809838970822,2535567181847377912362416486347,175308412312760893750130640,3765455743086901201,3549265338453866451,2540197327416473557,261158971133843769156974552,295009779743183624014018521,32470161110855148255196,295010370147111160102139869,309517775202462693835421662,309517479982482315373721567,309517775130387494726547424,280502669871783671723472865,268414002115584923433711586,2436527147429352313869361100774,309517479982482315373721575,2535567196016495094556063184873,4143749314887596010,21253117435799869372396,354068514879470,354068514748400,354068516059121,354050261137395,354059924813813,490425408829430,354059924944887,354084356372472,2972668238117615610,2972490115086301180,2972734208815151102,3260969012809840639]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 45660441063797445604023905150870192800144878234528041241919023857160162194691078758895888245711793282155377901139105175020924148506323167742839732504881109825016418930473993301955030846446942688985606258099330190868099898120443736256298055179379921757350525677977089478798442243994573421518594496361285045442781736785413345567650538616538443616224034789037799198641292007663918188441801833954286675134845625330002020822773203819666665028969487300795735002398291415843294716168705483352220681085233029535069732531351569520022388497173224583272883748909890851339817293774653752429750032445795582742400537467084819123509783714498588473638175292708160885794337306976461417925542795914225232722503498521314013533685454635699895212238152706502919735043540512723857784194326353109040979421257703570355699643712903972299122628086856365582395682450658147258378972968717754333456138640651322489644973362255682284859473576610943299106324935015883720312191684109794999688509407276215369311707078386886798574555843756804517440971227895687540877124997087835337984856252692504149188661656515793078110362268733046240289176472345049835432589074584581704153361371925599271036862539517656458012213222494423500004846426690469032105678045082853300548083165332306123653604926457212451250324285696188593351408192283955234730547393407062696945628432148543714540422937744004620044731751969142025017981947268932231941320222549209750446170884334755360097758821804938091415158644941270787258570476165133294971062110944105557735870069246731667123757408500451433967648148029595073284383553481402505226239209243690969129903125239261699312682145418248627118223392657846871898107660162581333410325534259970533506324359293282157033495388400071444889421918570382595857659148428737849362405197566401119085089658443455221684667323932399465407316022853726860059259647934720223082298413715906349802371074190490279808203569380413678981759868848591132467556007065765499634264837358123520314376813737707625825326002838540400257938593339318317957555760624696190530325522786106175323007810583661545522179150578434264659430337988198134771112576868154836761555212995261078979974200777903763710202078197594611093489944553643558942903256256943209610011884250823270494097827610854041096289699784817713427793991148800938158130852044296323287792294155614247245006965591749486339153071037748922479330183566946041629778803054364173840504500937156243258618202075606637773151183783764390304134726661275061885787548990826733352902055801458400228013743759849854446949845385215283600922252208789345039301596329417715613643026029424138027400937074740698227459089072267206942301739735640504603680111791473191389943546649168404284302704988845239645812898129371652235520217531524216610980580933262742944454636196620363749849224310194430742120462470830756059934078046406599000416325793863373770395371351583670613029225720521010714329337709284265662338638775454224489494687297419796602461809231157662534861449631815218837226305711713806536803339303821918425404044112842938927655869161093334004286355273817419396407889462302625697825588000039579102263855348414657190366128888597428586242983862643763383176649654746162117852485377671564149336271460654507503333038846749059061674265096202757122051006133945791819431861243191358080520775661229214345933121041228721564248386719992201977989604557745478083479906315339164678238602648578228152610897007920054728732725761744494621963730006298844171304047546085447324332754801066938534544539859523952690052476088331100204830673465203874683236845219484716150960133010172290400707445409892629175042185854761850031826949017775071517820994984748256425779131026283730829201212503286311933460165968158513182246238201561931981447557651132724741609818334630179976438691270525)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2972734208815282176,3188867411731560450,1862037131187233827845021939716,2612389060799117318,2612389069389051912,2612389069389576202,2612397866556471308,2612397866555947022,3188867411731691536,4450046867449526289,4017421998009038868,4017527552736049175,4017527551125305369,4017657310945818650,4017527552735918109,4017648513778923550,490433461893151,2535598632220019807629448329250,3440890868370454563,3441066791841511461,3441066790230898728,2684330109825857579,2684468656881678381,2684437870556100655,3909557724138584112,261151591535423987359954995,2535528502124990996161800452150,3332804475702491193,2535530924109403459470811740220,3188689285479151678,2139382853850444941248200194113,3332804472480741444,4197744124118710341,464018068879431,464018068944969,2416724934534098376052332738635,464046254798924,2792429696632895566,2792548452479613009,2792555049548396627,2792555049549379669,464033369897046,3657351731121371224,464016995137626,2139353837858769817989548882014,2720497454437578848,3549128999012022370,4197788097068677219,3549265338453735525,3549128999011891303,464046254602344,464033369700457,464046254667882,2684468648290957420,2684468656880892014,2684437870555314288,2684437855522797682,2684437861965379700,4341859285082716278,3188924607005866103,4233759698275678329,3080820601482786939,4233759726461859964,2792555040958462078,2468265085220173952,3441126189897169025,2416724952245134482804092713092,309517478973429688373098631,162183341369548619873234062012713744525,20284588632009403533236806792132754,1023691661655973418265951365640885070346388,17525824338742403137670774732372120,2139353836087882364922662500508,2179001769039914213052313909406,1584744609229799866261507422370,295005647204031172940773539,2139353836087882386913431926951,2476107382895605861988705384619,562759980039933318798444790584485702141434167462344876,2972490115086301358,265995560072186207444809905,2416724949291601789580483508405,2179035624866523964641018525880,3495186971437512889,2178990888707303371058448054465,11419266594095506054699000024381580713002186947,2535598623363853195227310602439,15255103658602459515700996044234771974249461961,24989760928045218410403830220601547,1677081660623366113980497035435472140777676,222460061232825538413082833,222460061232799144765307094,17525586639744207581432815928752344,146230333493077070485627177883463858394,2535567187750336002755335043295,265991426884744137440901345,11419179461871154248739886389106887905738897635,19797810743500998703721270160406758,2069047730222722469430040833392842283858152,2972490115086301419,265985523422114250039245039,2416724952244017590109391304946,17850382414591769558323122244696312,295010370147078157573044474,309521021757150925104625917,2535528505667036074292213594367,222460061196770348283214087,309521021757150927789963530,1393942805241310326457598789238702522382605,1862077021163912119574709811472,2535528502124540636199600404756,2972490115086301463,227305210901574451905575194,102313322256600205354195938239780006512825089669405,309512165590534127604742435,2535567181847161682392813156648,2535598632218290346207700859180,2535528502124540636196915919151,23762198919780106156337,2436561002369383513182115215669,2972490115086301496,27302712593711668836666,15741011936721403406129731806181693,2972490115086301503,2416724952244882281224959965506,2139382853850480965650393872709,21990987068997288900936,67599803537030455019801623706543505134179259660617,27586166844002296904693072131668298,1677057734519531118386834443955170351921483,212691976284966962229045864131069917517,20284271680684641729527246727592272,265982129275274273972173139,302264220284638547669563733,2792563836246079831,2060145019929569753386556733785,295010369786686834901399899,295010369786686833827658077,2179001769038923253998324431201,2179001769038923253994566334821,11151712112845178470725480090967668301411006822,222464193483646423903517035,1822441187801892629188895848815,2179001769039553887690138990961,2535567185389152761320512436598,3495186971437644151,3109892780635281023997754358137,20609364684466381912979377129994620,25476598208669849313313796998379902,27585552825742073468294968369887616,499231700072833,309521021180690181393103236,178933714176238056809183625,28632265462632775563659,11419266594095505896260812424867961512427141517,11151701217827911079054630629901159480139495830,3801394362704345495,265994674376269090253584794,2436488465935195234675234453917,229723652836627264710785439,28188804814406493583776,93546631938830385194733265369530042598438543964578,178938879895126626464971177,24351882044872393013678,20771386281635637356940213846161842,146230333146411545901442568173183187381,13387628424742252498692341005859256,2535567187750768374711600232894,4017630898506545601,2535567187751218787452505569734,15741031743757899559373601225587144,12692512971774623496653,22717160450616915853605900854639055,3050428136091370625695795526096,696981374021465526447269196410940669344210,27747505066844585657975383475927507,3773381483992360453135567305172,178938879895153008301586903,112547045253924775394441577655470505034659287448024,1862012943815647764144939350489,15253610108282928111806402847324634,287123632921345234632557280014118959582,4149729768505872310988493044191,2476148492572768019724531808736,309512166599507567756425697,1743213024845627018571385027042,2297877869817809644562529139171,696981374102832854189254092314735495231975,309512756606876441392724456,2436488465935303510184976660969,2535567187750786389109841246700,28042366006442390665710,32765381086824289352176,28189219284110676769266,2476148492572767907574344202739,2476146073245118958431822559732,30911303466232076759022496683538933,3733767407458171298338079652342,2436495719490221000041488464375,85080409288095339662013562504493021689,3495186971437447675,180147804741904359278655996,696981374021653693336929995091658354080255]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 6666854441513851545401487028844436156249019594556804813450272666187910847880212778070470558927437126027721621243959361086549282484609698869291011610549705745248619675121685277407744664190169683524173885426012397859797886567559927519892421716792154920954124612713993407453605256695034442286786419132464112196744581235337801207123326353730007964613100089752327578576854015304742343396434840562898811345333280219981843876854598729187983420386504010372150086463322612823321008862683282436644872137578209394681948149264680407289347982950340796441621865274270330424580951935421245701547581014188662485991202042178985110800938968848283716490430457145675002802086585085553288974369009871882682041178450122323247559162926493023072006886389568642212040449273247145263393350877500000829650798304368161996515292999151506061783142415563336797592171681827075545554797086004316615124441953031563586751236202867093981411774088713579829111219681741088056948629895280663018759095334745898233946356230485605200112483471538991545004137707799747000359093636498155631338818694490186981965643846729124183743621421699234810484439881310053754279104817331534250638958294654029413755187886000348315945709794683309175836430403902254210334858092903062132792942140225195834889346032473458279218036254398813011509702629407018255188481694586988262930184185811133516800585816004777488890991762331921637358969202270247054873297499799520252195203985290069784992088286339749824779327290725484043736850920228750039466107191323373254432337726193024773253099412540081859745139727949528620242450414121693238491028202783434693528229001321800615036638919000322172315512472734205469156662801057394317128033781990064176968893622243052896062889442645476065592349091047663484905900400114416743931337755157095836277690685732914835437414582781911792544635516156619869168971207436753579846667227260018823363176207822317497484470965066642759554553361929781511741721744133798444797840218800235832388227760124019902411290091187097673442861649965337654028770011553892654957032445609005157839661949400099831353578254922407619203513927097614438304584105199980503899112045184617789367547198944887080318141339693201827909597105953178008326437065804521152163933896383620821908807437684334909786971595119887801527768433699333564465974280095977083812976224335309700534833390013858096577528555360516003420170251268939297462194577890636699921227768247769628947809891585671129817675937938131312838752865868030742111833736014347561289888459160864135867966000271766454947244806774919123325915645582324374735232281196267251511639911470335122517213057217212717914145924769745627571738593864332616134894359707467025135420609555373752719180575815689082954406638217599586196560309497007255030674983672285425484878242264026300833440857458083371628331959855034935454594071003507141395203989580523251258996224475463745460426330764474605562829592371734657707279431590049370314448727083960427790250554215313687509620790984636572044984720339004933171301696115546298744652659360408778757011075359319436842810086263925254550395644530234892665631821528779401729284146287175873540397913944724915402658156244136966535554104640839463072940362072483599087588662708117779268621226530379996486274309630684107263129862535050683426337178659926726171077608813185748691550431501051491024279001050866074128445128541935641220076905365027202221556549344363593854652699394129730366673195484705786513360706652239280544701129818610541731788035777547002819638558967629316705866300312654747714095057671111227603379748381721276189181)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [83086567294417965409935994138600815105,3723878398533872666537954621954,3367343199425580946204849388038,5709671416650000944745686777957034141462346249,411052636774753270960896524,23041778062451322736520375950686734,48110946202018612754959,3773396000105323967912179677712,642515589602803595958676154051202298624531,4100204916478988746560422623769,206039913505679740117301949739347786267,9817835181057098257368820416789020,2792506679895144990,3733767402735228284338795854367,696978715322273227600487835345310192908832,8729801066924000440592431241256293008423984034028301728297,2179001768596309438631833680427,227291336896332418174040620,1197918891975525119661934657561216760560174,4143678938357742127,27747534806420633621568619306334768,3426805430249688640177838832177,265977848964090031099492917,8337443296346079149033721660949054059770372176430947514939,1584742189164767547331895409215,20771069296448555833488975456811586,26417917381130010278467,37487225101557207546437,613535541901894,2535530924108971113908731656775,170159277548837450386675097606514686549,229723062540948864044317270,1822441188097977388658890390103,2535530924109403529844924234328,92083501657,3377249142165989476785862621787,4288346406447784428053566470750,696981374102783355932857712861943040981600,309521021757150925105150562,4143749315692903011,28883389355890008650011869976869476,4143749315693361765,4278468282136083506145896512102,170159033842957576241320309725623892586,2179001770810963784696173836907,664309612308520435584188337802003962608237,229723651251289825521580655,2436495720374529804071376501363,61151384637548299113760397270763485816,21990266517249118485116,2179012653947137195039713278665,186106929581523758402573218820060297977,1881896164924355467269044058881,6277850105713523867910082227909941785769729709112888277814,17850600307757966787800986643512122,2416724952245134482810535164731,658570912127622102469649132745603934163392907147492164,227304323764446080327891781,2476107382895786019169014332230,25962752021863400147132927416744775,27585225991437814779633170419170120,6277838140765306643224556075111274120295430153848168528722,28558900489821458297993273677757268,1862040758555420834251206998871,30830530399283615051713956195253081,4017630907097398107,3367337155829680722555200912220,83086648750887061778014614281056697182,2476107379352407873349607897953,302259497341694917129943906,37782823236932497718120,9411969098237933552444262029507434,3763488852275514107713965407084,766329257534986466159769780402789349649698701997652917,6277769277727902601227597032536511492277802038976567983073,37766820543152168570643144202104999860002264747832477949410294,277818063226805820840711114436973313018,5709671416650001251798342277960513599852133374,3773381488715303467131091958783]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3595634156819712225162413349072876205549183047361208584569061771626728820833639687658293840807385109374614940411248886768284272663680211853331456998607653236692084539229331761922363006868073921381551158366192258161207839783678779372337186618922906881811357594248788372551633406622597889087959066906273821674703740317465516012850208269662759906268271692220478199661742638279454563301767406654402506372962212339077417276534261344170255107526799798225670827504812273993772821727448617178296349836786936071492809948085859618021954812124524806265790544035618628317853477801478319293345965594107062032414016950994078147371872694006036775354508246875015355970582996714519881657358184636209965534694183949034555734227758239323387801889358167235017667015349073923483275002530399994982207901440692484303279883560135774104195560381699860812886495555863219992471600914288850027483231299930698933836739426429623552118347981160815086618499271672763356573700441345609046410937714785166321937294008668898078979532342752388041614722137403991324640312429280239386070324749820582038040683773371408313790847030157986756414147586778691494607376043742147975341464370352435579075391303944638041019111063403015076169239799342916421714067283797104869046919207230196511100665792458565619221914748493872549676104812221130582834878896948907321095574238181483264808854167866168463316119522766835285697066733339353306594164817273999927490943762837929438418425109246887392143919174585255569356184537220738294858673753153928472984959437104432698213791161393468746738692391434067049695109055665762268521109173446850841335792038368731635964209504508135112775747706899503632383688566647668562637756196676459865563853780809505199792022017755543291761733933406557653355768388503546537695515644099116764741822155079834782013192201322691964486693347476820228822228962214138496474882811703945531464408279364867958789033391494131610165125475136806434411939671444768071576546501310604227362316420168936090753477712458171765756099093552938818363507006056860567756459646528474827419808621764996884282928054829564170402031731514771083400749944335183695516031374489227332454843149170472564556842784382025256583776873443765579641627980557826236665407149153716066086924153345299972796024711211766934412011735676272770981462665119213734624645035904608906105889675378119152870868132386642570946933399891616743556262661921117968295119614511990209715807196966461489258727939601489747059083376854081561782846671323429070414848682485912163716488469140435228456199330581108602305405043719488844896505470087873645578170658525565314281083756432777296377046336366502713191052594252536455368840656440841546981064822705324186626139434814350609768190268459130695541615368440240310489713241446651508601942196070411671904739589231502027341253274021797939762197932583783398406573559576517396687008364351511304233036229910043857978276967370200945289722453901628467854696608119418026044651405116023542549965975727089649304990845212291781184012008340548832533999962559017693440744500039044421299459093863405096762927699001840216065291211712570331066514548480922304797395894363310308151867613910124)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [85080734143388035129756943588486953987,696981374102783347468605853912697190628356,3367337155829698736966596672518,25962752021863400147130722219244551,33588938105379061547684676461804556,3723874771756071542481411685392,30506576346283102458340553564765204,6646319050536228330967472233524972126953421847,249905248999747462091212986559145229339,225986365603534356059242272708207721501,20365738084727934642526362521582627,135411646656250855805172774,16771162278956257936600133271611573129131605034,27586226269962689786492989234658348,37487999839433660841006,119848754658780528054324821821315205604740940381231,2224402958725548963135236653453295673003290561908066613047180626017351,85080733965124669472608123210735696970,2047364698541441415172483214561370580335691,22717259502745167768594296716541005,22717259502745019942440127907380302,22717170371062339221214503979596879,261149819531122197645769810,2047223800130499284337992386728362643864666,2476107382895605932360134900828,15879981794533515820307742426436327215754820702,1361254429557324682462814971586443230329956,1339505604661184546703935445440079418113128,3801394362704542826,1344879000557802722470616845817822044634222,3367337155829680722567013481584,309521021180690184077524106,226646760909737184612761976009691380881,562780443426974505923210736112784680803381247231802527,22717259502747676525808113498766500,3723878398533872659940615437477,297428516934245581159382182,12489756810135183386921075174640556601319767207,27666078314353346804657633293384873,18662055284854800346314670873033898,51428000829680106942937419248163854065090112755961311284608177,3535697001172492439953294376124,766315005083997910461419471320776412603156023521230025,226643515635068917960173078364897033423,124604433740139280652681504781432575791272015314129,1594617904185199455257750322391,17526071955766693655895286481698009,2254115479218380344058934179859904699448541,85080734113695608074202036423965162719,46773449817457150202288278379852742648458239720673,22717170354137377494408116400962786,14273816440632000892361347652836554350779186403,6166436880405666702462448698539236,85080734143412213646149192186953710821,268413411711419864377474279,2436561008569110857401629293801,19797771187452755993788938393894124,2198842668740582103307725356270,30911660032862813945165163101732079,10142403234181880543196274068438256,3763492480381030438517520350449,14274164812679692732877399520326077759037422837,30830500685095894815816463125724406,1238062154223976492112805772536,170160007675924376237526774384375381246,2535567196015630295673858178305,20771366402056803282831449729023238,696978715322273223973710376501422668954888,3723878398533872664338930384138,12397509179584054869263,269611267430957639738998032,105504947473,116066324010511268015684882,32765309020433084529940,77102607424233405043530158573735263509,295010370147080357133565206,2535528505667036265609921183001,2535567191292543236859000274210,170160088805573673390932903010220391717,78431835192207130394805684115539180841,3109815400527848093798171065642,309512757039433114537934123,25152079655011275426918013111942449,279293744052100872827845939,483588923893469157390236980,618771989268334847270774545426947543012049803973129291789610138942,146230333493101250035307367768622251327,170158709324451062379693569562927512902,2476107382896074436486033653065,1856750750357621622689158828159445756427595,413466503827186209398766927,4610661042741254166782012891628135324547568433510076493678295197728084,17525586564783575389440736481787225,31141022650073090833754,2476146056419796701823042993500,261157199273657172350483806,297427631166020182354902367,17526062069169126805863081129033057,658858448865713960864436326133681142152547,145083791010829262545239400,295005646555306118412516714,28189525564073735634285,80427705743791370236708110361745603954,28071815644159003523500868197334388,222465965307826231103470966,222465965307936169381313911,2535562346143667053300809350523,302264220284761692970007934,1822462939316628268801447443843,1938474340153017067908659910103793077468550,372361697398332771928030603,3050483746679162977227986615695,2139382853850444910465632714131,17525824248062192290779087361457558,2179001770810963784704763772311,297422907826676220648242584,2179001770810855577362595986841,7870436635252478714233146145652124,1361275699802376316936865365077314832842143,1053637457393615511442467236450860340031948291594927530,95841205675,10223443762676832205735637024914862,1247978974936118802029176044977,2179001770810855546572512312754,3050428136091370625695795002804,4248750463800889492696115330485,80427705783416334778110239962509393338,234556846781523363584425403,411049094909814719541853630,15165508590763737024715908642845736852534345163,78929295988527690714069993148484728313831196736978,80427705783405450755916470815047335383,13827855944625606516547467118113518316577045977,2179001770810855546576270409179,25151049593384300097446884882038236,42387651298888115201755686329662475832165038603743,3377206820907361338047855214048,631628548027845799785976246170498867281379,302259202013680938396761572,15166020388071982312211377923124826670839250408,10385792160307066378863977521888747,3723869935315049428403235831276,295005646555328109182860782,21990050276291109502452,79098477698488855743814094301329767927,7847215342622820054804520783701611108261399958786474130937,696978715159736605054367635849205708013051,295005646555306118413041149,10299609292288685959989772395598771049920065698732033326591]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 5313861024085765254373207319821853187431829342036772629462640897225687396067275587555353916350847159556468642345202657370331922992063605479563341012603851278771467042937698881399643607531290214871665131102028557397879550251870712715277252974134148417284964394257832781802297272975991104155857616345019480702605650456690264930699205207821107545062956503016290067194348738766419872486514263571022015218465307916042585923467083548882758046980710481186882504835978023288394920230711359194452870278784205303703684446365829120469171617415511577550122328280100938434446799480406249604862894300069225183960345472533743067090616480918666630841866771332669952819329196253186808455720426643714994469802405856995614406655224223271032480352307363855327981305238644228329246971148984804978369250957347115801165199602149701983788256384522594913065859633092115130701986835127638200385766910267706104044687414318941237766019658547615568080508138530698703130271328086622428916339203510638713138315216606119481900639287805254039023178530478010322791623773043100467908170767555548391213300313993553166483140672889661094824917779936979473280541533841213567449467415131489732985063483015019875695746577246336913439978015785262697169915798802774991361858705582527118165409187496564497012552982285349436719633328865997542184699622318047551288913226264601737592742293473300499007828237942837097195914037532283136706511513488333989809352235156254112023570425145025299950977438852546169789692964158750742705143787684049674430174832856266648659232550722207919902518968601680860869648356967338266250431682959833902783118796306783178333073889538037208019489253946655783194607338768591655967343229611510991278050516893368616301961297607764461543490171151411218989438999169185151562382525899003868830092028092938645396612424756945169047886097054021081063080408078038532880223980018023670982012482773578666123035669734305427747382171067255041506358688414063109747874870282296698279438931147909803478964386111575736501855303698405007443626206207549142931925406015519368762528806736786604586781165209319271258931919369969235810568687537284015484240026272110781299884259483444095210152895211067017066381942810989223237635420774268982211077455390243892516980803223728785193236445326484268771001499632296821859633923388045133742110829461993697289257061550828877785731589206045364864105706665225987488724436863712332790050181776102495989660021554208202302626094651281693258402858431040112055512399298371614949853437818195221923104793281904512729440897579516543688082520340126665713458669731325151270465727011916886199381940550276232462746158443125187328798594599491104660666225799327424802786997360585077147780025903630700532654803745518193763463172863069564041521723883522327477398500143565892502227186755535243471973268908561944304489439920994876591005468822341141682916368954323463081391011976626736379394917695799415595879719695267957496819003438799517689359259142027141027525697595376363666790786205759550675272796483368082738871081258419383127137570577218290932342849249955124236080635470710445377218291278919332548788975693389590412182780883563278939350769091005753769251152166602193095372727957495631009676326912413259843064264093409844150541715866304997628339283550954215336078677834604634136801314667721823354565313314048089649890129812619704809108813057166719733477228971516754741478734958893)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1128510921842445322150570726809426940041349713850154499,222468621566915249094475271,20040209228123913803565399005609481,13783254491442385268529148977412530101883289107,302259201581102276361797140,309521022045381309847846422,59179425048991498452504,156866753964348672236113670823765491229,9574198631861074344024187029110305,10385554469774746913759484200140325,19960030464284773226255316719287848,19797949462913132638095028219297323,3525793483219698919139366256172,28883300214535773545715043842244141,421299389471632994653865723484079982288593648785794912706064956984,152341183373805277363191353,1128509460162402029659407537989890330717951133055860290,19797493736543510870957134248164934,297431761831516819572932167,170158709324373689798586207454811143757,265995558955293506300821070,1938332112757507695987235897568340033551953,261149819278920614754926172,14273173899789094677287197822855458407661977184,75533689641223338574452301962986013579072292166702756797103718,2535528505667036074289529110119,93545918140744171389258403093958247819180071239272,3060331656406446400389478760043,93547256359693286894323311214317986600133297454701,12397509197177315573361,163512569563420862270546472254109957746,17710387678580137279091,17525586607097750215592010184539765,21252829110860616875641,21252378744308864073342,17710423707376619372159,37782246776188785278592,17850382464161565661797188497718913,227299897284597269805317762,32762966897912428904067,778313937764099930056487358123024637203672038511918724,454574557099129827499982469,2416724952243603287535537372808,2416724951357637125835953290889,20771069330294788983523886358216330,261148048643691121528815243,302259201400945096052850316,1862077025739064935618865577613,302263924686373405579427470,2972490115086302865,2535598632218290372595979927186,309521315175594685394337427,297417890312371743125814932,295005647204031173746081429,295010367804962257611538070,309512165590538525651254935,222464489568375107572481688,146230333146418800636951876665642598043,199491208079462600218164892,2416724942208574502624268402340,309517478973484664760221349,222464193483615637577940646,411049685205625083615919783,413470488504063318486105768,194655505881982355378159273,454574999820961199659204266,418302649899564488285142699,227304324845382561886453420,215201488548504149936586413,261154395440589170500320942,3050406367014830200564765834927,3367343201196612492469042036400,3367319021352054646369669496497,1267796893239901507994285391538,3763492480381408751883483233971,124962361041988942659363832724624654004,2139353837859400339530373054133,2773090875319447709643302387382,1267801731895307613629821107895,3723878398533602470356085128888,3109936304769268715004125068985,3486193907448908468233561751226,3367452007324499133873663917755,3367343200311222857509907349180,3763492480380958365525486780093,3050507925786769825484184895166,2812717046425161880693453143743,3387150241382492778688722812608,2139411873677871924543833161409,3367459261470054905574266420930,2139382842781029332370493980355,2535480139188149446694084034244,3070322223512118582387451674309,3525799527848742942492641607366,25070326071842998660240619355127495,10385811996361914633713874610306760,30911660032858976517959488876723913,10385831804612797184986214895861450,22718131052432099414376613625413323,35049271596843900567822913788198604,9817835173802657499598157733871309,9655338201605126082661581664698062,10385831800984691560569015720623823,10385792185695836269885367168319184,27586226269962689948637972740587217,10385831782852132377862097473781458,27666444769999501867644804946345683,13738282718000996428255089617516136535052402389,85080734143412217483360249268320091862,85080409486188720408872137418126147287,80427056776024415013560139935677824728,85080734004742378835490790200476581593,252582202618211347725894808745542827738,62480856071776939824895220023915396827,236630168356864220158076485660740042460,81092481971254935984397990439313686237,249905005610817710570820494319846473438,1862195270825495546350219243680998410108639,71984665309959629821613625835721025124265133227745,1328618562599508286771493576978727149289186,631626554185891732867089303703165795450595,1742451759360314054306323183633554145066724,8251929142703912956363930699556066895032106725,265995560072186207444811496,128617853685743416210352318952012805102528421314281,37782318835974060818158,265977849036152024794545903,411048357040051771159658227,105189091083351336613101328,862025169780497,870821262802706,4100175892222956021918788075283,4238854199403049681863627325204,60212442717119233343253,57851259475684410736406,4139818997736120915357194600215,4238854200878951337349124538136,4090296558395157722405216141082,114095865627,4209092854719988327434386947869,4209138802166554228795532066591,4110074578604667877296456810273,4110103599023723806803602128675,112484794148,115170197285,116241907494,855428100013863,57408537617915381497641,105503964970,107652431659,881816379080493,59178344013533490069295,109800570673,60358935634250901372723,227299306358159817160933173,379616137759744881664638774,372361697308260779380490040,20771366435904954714026872734629690,374779844185476006260031292,413466946621105970512445245,1267801729386442289227089198911,170159033862816605698166578207029346113,1267801729533547834463727796035,3367319022680220230683684945733,17850382506479134815022587072364361,1198448072523617996411598323531,3723869933101314032173868957517,17850382528234634101379133168566094,1034583357800635500376209931013790913937234,33588938105377438162141992201109332,9220421154325229633909084579750112617091863441476042768214,4597092200110700693275904979541939752427095124968023485408747625135995,421293362080686372259408954740745160308572457875615435954426888096,83750451303830476575776355131068661666,10385455401926031656809066318839725,17842458267687227871130036268363132378767114158,1242249362158348048608959474577486062730125435912994736,20771604159086832165308395269275571,39314086313589651897643425300899791399444035029737809201904750549375664066,3451284593730018652853384410278164108971073471078516522061385718972390,265994673007174803532824553,124344166344406936023944394148315926733723985269436544550484853666350231969802087570227188,3451284593730018652853384410278158126309198262109600696366722592686079]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 7224176143970652100834337551501009597369413922181966079642789598050897453261020418156767011541340408092874398454790305537670682723070063989517057815357547532566470063646031249533926761322365080325137813487236634967674118512865900025389330039459929481792514701278053503372830736117142245387543680005695798109004986893213691050340120742762772056821031287832877032101806038173992268069972277124879766750507911786927076414268967629883774058994082979876636076231139929107424993536758013776937050896323088098981140958487258992103267744466231205598385666108536863763161232637734690607111908598285498661728808657440847339650256012196093619672998186049511952391703560586549368456177016222754922371560525929831719003480919266696865699161379964889847685795699944231401239401105312114253109519705993597895457798887827766816214320274502720256374211809462257918196451805359064971469673754218581803877840235993324931935967784092357967263431787239370966244224771965138855271599064121573755613680697905178034632868009371849922483038188537513834615588325379658225872349280848444301705232306222367672598311264765012284279442080738703323285804542336088340492780449521920653437880477778543983936115009042676072595748541210404351609581142522108842514988578662526363777681492583617234723964271451998341558363243565689979686309387839204618903707146564451365036848357980120628501656089859076277732777156878729582273201354626750875950273958438256946918303407768595437301426279849738996313345584969016276754557663793344296650199296612795530049825122395307319391321008908687681998329602103884319093421981880611669132461053429814220006282880101758424067560562431421823297491754172954323985823335226917972707598979228439935769523558576426461273866168970600162140221712904375615842605045737928467862976816296797053404415608041534367132916027368474672316031169373539358883368471344286513768587514826290169354165803359099084426278835015897487337952742353890574067814541085736076052326656035972671572981438231910378576769662584248682454477688174994555133714216208681601607238559068477195405783002308067485955202978115951890352062081397998345035148827187787435648260016909963053874141501999757771988020923979196355499930698662432673815479752886747312531719148708804383511776302145504025093304581868293934199427765834866349669029456214978941723797478934321557337054152040473602105193698282009037121187624966499733484251973201128124223000916734618331564885648396534169678597909560685601611806640280934985475321701952640915645249648373011792368813684429419381885213721275810842109280341549846504635939812243043582721532181811548185052812691043896329811226192658184827003876571071886451768086508996669569131977519234868299363815393465472468260794648822207489038711555787051842583759200573208333675233451098583686089298555155726036430844512400306988655227587711490481687492481435782125655384578298523017922461814252291704767138640273317002210454132953886288010811745001914531462384672537132325531469620924735404602174026573847728315087867880894769265804310313003569836539928395557538318590181946985651065718205558788838290312392525601976683852737174415501417105977436738342015632521038454720320933783791316731960908922375147210774482447629172518809884670701849508999142517283305584199910492888450112458943652083775502206542441144147267260228064091186861155730882243635856897237896421107441845773512620792629570708345398299632238724214992738626112955830969540498494451912443068547877249002458267368161519072538618366611223623524555429244)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [5174339174410589656417957061833347358804852820,6130640704414899490249023323036519203580183230023276839003,295005647204031174551421060,130084529662232776060972024292641147117113460539543,295005647204031174551421102,2535562356180713624567709057300,89159985959280687301553372297439043047237704499483,295005647204031174551421212,146232605033848810793086157354756358434,3377206820907235230660681810248,67133072907567808926431998417259741514,83086161745263515879844439064950128975,2179001769039031366773902295384,10142234890052868894708407901241693,17850382535492616597976547553329506,93545918140744171389446605045124668958693182030292,421293362080743256826360259051257822861530128301085194711798137322,2535567196015630403427608445419,3065344310970035670790919761283165374730346424808199307767,11419157679806875817354655382812878422782394876,30830500685095894815816463125725693,523489230676298799354888703]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 13804574979632104528922693744000144682324663255141667207093072174631151006115495947891731384516175594885093146570714535039029552728026409189271823203115219028681521428110838452219621469178164447805811478025972471994342874117014037666658651490929351335944114603668924377937921311046740631873274126341128742417255602705820384305920398627188130946663045561116005732843630727537465496316833095608742867128855981609702878327070604854420003484708795199483097405431561526310565765025560785705095154640921927021093469298336408459750394225390031607584668502358554570290027596404335837851820955642705697938554517888656695665048587179768512753293072350792298346419891931857988329203026919777168713515907007222605391919740687027532275391117454378852163647924472307290732442664555781064120593537953630082755091802999373833938879175311970507914983733046597621855060290976314506166093737592992951322338041968569574733291310074399342323178919121777492773969374838596470495912620753112397715231093787631275297163133601957456542065911857140972480673492935351912799913729449105234946061326792412700861203327217812016575980895742784149435034198552593826159681773534276785232282161736096266344293738846286914351378026958870431774713103558568801802049808261841117824061574006205687828886963461764544090804564902351021548243453083706995556463336965354175541030719933670645862149031868773991310927547290143892666700498785490911535593556627160717735982267797074485943918409730177401204012294541532731547834701636095634164883263160704015102208451465660006136862842550369642665758337183404431022282397029925872923763461372034034219790124768511268782660823632063923234158096114965247726486594194296141581119383513380615228099979954262981281432382279901354256804676355399956882911578541718202304112874085533675835225042216335107919750036619576134374724123512417386563497042836339041111587617709181565965002713090244631144211248816907432239146653245538581950108524389937336975477734157188660575037217030233375681919493959954614397722309612018242956796781431202608488552880494702677433915148604981282921680810819663836040490254257111834571024708214003643340831687059852306511191590906579111799641497132427853144702707534441960835427937069520787951639679289369843134614171573705842996754140965052500043780509581612592889435206832922533804232713027689537586776827851145082626354359025881688675888877985953701853631632414588685736830575927246048799788385367804654035872532116080692888295997297258531940719290600215447173229269677921784847142097704401941047202155961849333968538183291038973957212402921213391295084386633773049300935000677202500282864066301273342811689864757110283493235797353314169058650914794902633862277829214617754931329433605145931420494421940152020939566219226585771515569351820025507563601424553148535569314208958387884039729443446872737849987262279820694348215549905)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [252563705030902358955804417944690934279,766334008842898518835971941756036135279420352400605838,3525891407391679324835229614833,2139353837858391500227418538738,85080734083975371739776791541396947767,17850382429102717037081531020886840,170159034120308125309353713058364408661,3801312996427973462,6277808200441024769776706656582815116122794910530303050600,3525804362961725544479736349546,379625583573581129668281210,6277808200441024666304282146865458900836535963707549434776,3451235221562380994951957473006535086618745054744381529518104371839907,6277808200441024666304282146865458900836608038899411207108,6277808200441024666304282146865458900836535963707549303794,127329684418562402058863241496047812841578384987907319442952720986674678097469385210086399]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 30571385979523355662797624375009487763168745751157222814723682859171154635563426518720581269386682251538624086188589450146072412742145873781947808044175710423241628220808117047122075722402731259498437655115298247221119093522471439010360382941049370899780308529681215032563749155034890508026409455290238287813335509043911935136351392273744005583210175042257242853799052054140296203493407621618151396033327998765725579308560063092704616221565714864659728904783086457454936899323117727031656293667496213728278865036638633294780593815649887427972937996806041914225887758074926892493003946406656096076590165274995274213480296816901317054204570368956492021407372334199723782781154275640939226549501262618534942696459365641588381359873633949912335979052840566738764456452086783408755680249599470767784778535450156295354192822815670707473181043664030161634278434046105193329976651474134691526258689453867439292394305985599934281559144707159927540036097762039191076263546643823098812210328103603161398458629494893989982759160327539711230318609473308729187319863810365167212643682956913231869988881397127594652233500548101755461028201267743494387419340182260748584837386271280878986959143101329073248705014816067905133608356773170246600181335447729374385151620678071533328336622059975518734870354735318978119088175360827724007519831798774671927514808009853457514201147698385126510793639637863116445581421810959787865312478115596702765546290969378171487331117858696980581405482935221581173732055276784407618062436232766528510678304536527995224989079506927029633538917572393445286357935462486181469919842073103622209615432595314785689209122631386621709635581946100361874188025293925384097032469606134866915923104466237828882608286646315357425066624406307871782058409575860656404623703180197255665959156825363296014897123554863760570533852602350110929712543480693111776157305220366023310402734260211334898881834830048463812633052402707018047835797581483357736580289348075217517074300829879815078676057281726124444784103614226622199132363739939522162319119715258734764701284122981574976695791573654297688977805900293408622239699124753356101914502390851169923423295559921488358466226197514459153221937186983137780772239361924876623961853044399547581801207530911563511873799660104014105108276270483058881200015828312262264763186346615756280512547579655468412449328677719629354520302973015386869922459430295585166635978431495782393244681167471807688023337555575329807068438976920582565162059953060862272767823549923379094712865215837207382676879188034708378839696986596836448425397582437128115435717364618947895636318232588107298402895210003308799996735490737870341874723726020335468833062888794552757821524467227641768601553203413086549055686138630705404595443165194641240415065634325889984954865123364471642068951336840571588177432893)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [15701085895460817213919474221931249890015331365,295010370146974805091042353,83084944790784984653429940095030412424,85080734083962077393206283680437257384,7552796588260567361225312042394308605307905074127331542191,85080734143396499381615892834337834169,4522141853204432059,93546631938830385600094231171391129768460690015577,170159034120303289606327519895425402205,265981390811009777371202910,22717170354138705659981423488681311,2179001770810855577367427827042,3070233958939589835101693494628,12667324228895623009886984307848783571360302441,3367348036162057254217773270378,2179005401720619421703330481515,27585225980556744479268970288825710,2281338068571817725767095456774943398315375,170160981271239324965703342777271338353,6277760289856914851614108254287940820342920688006962529654,2179001770810711462174520132983,1238057318077922088644640556413,766334008842898518835971753583105534803545421860193676,3367348039703832116382893655441,2179001770810855654345858237842,45611862756318403190303975241843529733710409036189284504872124383201478054,1238086332297592839738391053736,51427804778012874066364666719050142023106989876537740210652603,2178925598595612027140994516413,6866148777041250890276196172868611179558863202508212061644,51427804778012874066364666719050191552797819487895027922683382,47378669145849747105272042264606407248935916009929328827739486383319598591]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1145533362086407998658047737743835031310990554477411314888912612439965970708900842298547981702068114263843706837168252955080751183512854252213721234596271309577907189083247912566332010881519010158128517891408699164265511404496706301179425694399244148760645730827880369904329029708770140046500171973403754182887763718193128510670338449066240238083965456895317781134565820742395797903470225459551122354868475345003995660547812913499109980971626500091661002801545256572930290357558098666151584133315101197727051091124216563358158514956995911068551779310251626638449460282908979319262703159494458859888616401842718103944714193727843970630292157354752712184275783303656029531725565676099489575377592559750879926499418608273573817350535455816186203250217531127762975998563502445736557612985683679180490512665906266430751562565539558930397232855955997933660763417370820062989732213229066604809257630353749781881844316474625677665121977858623475239601043474722161614446865274391217702457133138196783255949500050051314434837191193736665445960770441766295601600830774874474794578677447951621086042631498670133880742990637647252983745994418255927840610005319573702741423723327813328174339492885469294252182562535157503412023521385662114532048530726499391752395226978109425226489694766077738474146292905999287010462168774287633773393170184637023874054867822026881677165546828878320672859313826112818235415249599004376023784932509187265050262360313569453545847319076782393337670769349541956719837207089922770906733918135118500215272278971637846162382466837967103234144497978864616769269419727220373518877148701971162229560141293145737445539844090380680935301977536839200036894842103497321990758313346607628275962650110717256812562989365444306096263315347285815664081825905080201972122409857574057177861222026789997396418831736857809526208751475919408053448461025651507382061671634566216844695823641160752979195600161041877958794937875928323807771131414915074796433553198528802242917068216903074092257751616627567083955433746975631358025103005915662536444248579822856308062719174919874462395315853735633600054740836827528909024353131152360346668187638797089161527888095611200593795409260958399583877929394973126198127211347764225359440838324130770640696836227821739936382023101424631222135759874470002142337887864256803653501812984765252852250302533366509669638683540245830539565856532022815030476520726064755499485263452563949463592973961569323739655459439145026467105640072768991714723351340661977399590036777765385000677273295730263204442667676114622641442721131862892575706544102644846910925761722864564328524109344793223101260740852775647257723177875652629666837749449769255904378005314155373931976145092343872672810459936386909414101055330951593639493186063732060216929651887638361923342879619762867284904368476282124917956896212776074309861523512823195894144)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2179001770810855506990093714988,146230333493104881830082445717439137325,1137479425212232262744467045054480004929095688719844924,13387628424746827345265816502945359,5709649635920062250837370382568409782698296921,85080734133505067882644987583461115531,3367343201787034445413790041746,16949764269774275467873595761050281692042774204,3763492480381300665494036956862,11419266594095506054699000024381624699105724130,14006261906214500538795536183126420027733886699,838177043401800793645647726160643563618569719560947438,2535528505667036074293287667453,1020713114463151649679745825178218101765048812877793032,2535596196067048590888668546827,85978738272197833293701408456329116506987997686743210247472915,421296576741481464351659453211622107673843086953230205007206205236,2535528505667036074293287339831,20771049489404384465706315291182907,1709662362672979074566373262137031475611466,295005647204031174551422795,122301957840065586793008104839779731276,93546498188804373124052159322221085322972491040615,20771366469760043904591002621364076,3451274723917335604525979040566334393254166454221596547011846878447508,3451235217544055060212986411153830588224976011402969783967781644715930,6277808200441024666306941008693393737544645724182082930612,170159033803313268296814833261853034421,20771049412027671774113232818292665,1687970696365509711139943132735709115107277,6277808200441024666306941008505220805615752028185833687032,1524526820047878189916588846318424259610620,152338822082457663496013822,28072063234584859884806285202212863]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 387862127824173821202118701069256446407748997632864032446438855484067385941882368213351236736374563431173743731575237280826470372426841227191416550295721860107560060536817344189388592423577843734453162028121209691548013963553400756593192035915973436639421568513380263006112960111949472018558424848252452300412194649898000634897958921115781594672069319611528740111111253172979678226733846503777918557458647330954711202147602809107401252752761107777613554748419852514633027476414641736490340425029039545571145665151019049567143008585535317806623262442663139308272043718132592375914200178985214309032670501608666326491813421711669244253775022210628422412940349093772537742555120834588814291603360849477666292524293279123407695948652243972222273923671616727288186064167019235163792104935093168347795100766961145686023662829156578710210366148885108682576037443126223990820784910030307094986536414772220401615294350153839114413671703548436490968425857246823427334519032033140681907159406163162282905603037652975747581865352711929549450567682432708827078435456940288380317956821924964311420695083608798423195397279145414805856999729275723349093899851728456678505206437388004630755857926628368288752594391496547480673320441551106148143667896567970768954332053269946872103160648623379085977731668420370873992718051845901895346625818290084837910091261415921022473964078735884189058214149071937944963081182954530810798175269307291661262263497480969835644182861568796287190507021854547348359232203584283991829295771943849340632106582142228655010650536231894383626005540205275750630350451569611822738363407056298311919942987632753194121673319218355514402322546856660320385594323217038485844431926951546426481233195110025617089495992918367552483079858025318920361098097059260970065177881567286500029861794498135133888784689488409738852605731456033959453146850842173581014251526379692981491463984435224035404738879384875822920255422677733476060976917934905056511879186881624714677315204992413165382280293319023666505057476854112366029889740793294551534292643621781120509186207906847496855351334196870332471714266345045461830743771354788415031193812883036347476089324879370979464427846804002994212562011823398269446087772673713923858267465005724738193656441531127797611617714877621265015363035473512018353771547966522179198659903522287070112726546729379845923036175056119410070517604479272529845926017447952868947582986890838319496444689435052210756890374651329048623611466635414690535346187554244708485032801693947001939545419354187112584526903183845754470224418946595555377306852834419546741744590016070889313288402942726029369953720168143723991215895573529590866490414405628614787262074662916932242685913777535468405805970278044969938158060311208569941487768215342350502621461905572524752318463910213819520917308687112592670708918510661939427264854408122177559933)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [22717170354137377278219939782117382,421293361516608285545040948665184965050938007758799882956257019911,4001174548153812828993032013840,2535528502123531816688930146323,27585315147300487866864455228770332,1128508728162600075627866297385605514300827531340302383,1128513114094656313208464515234418353667421371636828342,11419266594095505658523126095335733683299436964,11419266594095506054699000024543785074164124118,3050464403865959064571574143447,13738282688757088094964379444949793549161482713,1862012952670211029113599576539,455789384777879565571344862,51427412363363208486918498384479499766018998097255702551382506,1822441188097472906323976538603,100366612666376780110290216008983333357,2535528505667036074293287340528,421293361982591690771099549587003186762490157866265327870222813686,51026168376606720664060192383385732082168494133304750326598138,206414218007582369534838592223602834491345904268329860585316590443788695169828781737069055]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1690764526857693395017809035924253757999782183323018702136022270844404438522312900520178842322613823341946430916821659188653782045854018094448540883462772936478617423112436550911664219861767729011316112639118409462047935340920429083184980946369355279587183317732370114534669717349596443446023921253263276079747417826313585791868534887615431003166353267410089163600521237428529060813511028702247543162343390994580558417789477045709957795550771321167402259145523920216753735868960552912682861609747789701207085249378701817855734498355366828060211103287777916347807519212778006191427753886933313879466873295813499316274881459752442753253330465845398759354594535878114603702305037413733067793255203472599890080198327793388464993421888743326833816664433249565850636095734445207812038783238627646204027293838819227353196248994250426022968491920597856750391436242911094479548014210539992166072648505025132414452038098979774181507940857063000164265703651646717223900661491344801359178480120385147473713574265918241974838843832701735117775289829380160891554390239315281257380483365264402313503223153943859608648371524020214885186963749699024800927982155953994175350921517630330552879296347024297998652746221301609426552855347211755833080842565067950504833098609225379419026316295830374885942126727109879184123922617836415984811737527919265376973245540015052612460970323321023891535525157543183139573196532898985566072823463286257504776779927689326702190626090381834716850157434298922499330553394357168433746351384560861470552762569073306873572493574361257531215599234458000985064207868946986268828960278966536920713713150393169477210942487027702318565378797745859954325989156179977459614595682684217500486366934542697981539930538945215688881314037492110649599399199652997935363126991901792437993242443476609480848484020254064925537484060552906912347149408502558098236325913866024292821518123573386607103810336719645556361643910529193341868879065212130473857733957122960801822262439055681857651789741600854180344127652208359430405965122195495267241424555048805579928203509827246691031957005626013546687138034553305529936026967517027332121254838807863291015436390515679876909422646671269652396541266038422764277600174322654433008004091652546799218399145564582030655871399868047051631216842183590013686237834544111105331651646541120242022161734934240486505508457429200434758130493306743657986964074442362761875197248510740234491216022790380477552502630911398488489573375991305466436527177683247663716223173440196028383815464527272290891009052777385436796605443496604356284017886291020409369810659290854950321232977083048708589639679419567975941867271626502317037434938087839758613334533171183225436468924425025457937581625536142324520442118812536257709438541349473687243181505093586871283644790144558972439797358461539569072120013828556881387945774622447143980318749246612108708660878957682931858549972707127615784263938007133)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3525793483219698919147957242654,691536856232048327217488581739665683401504,128950369726184892140833679437754420011,3451261556666216155968794240709604318380125306423937758808522676292432,93545918140756802300294972167393622619188102450008,33670067738959441122821997867617156,766334008842898518835971753572223135941271355955006369,6277808200441024666304280605263666438659335855376595602344,3451261556666216155968794240709602324294673389164403650721139003247558,1897367391938827795312409019686985102606699533186756093532566138299692666531892172,12683466109561485368712753631224475116682062499620542681322878115271879503551410720968491271998463]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 59356666153931254719818486156090009628327181769289317934495100331484019688913590745747894328932056177717481474060893205579644616950447050151422844969865505956858556845589900643751919835756861761339840081539037555600961378669499054806674887267314263747034018072016660585698718094820293591020746236323478366111578041586525406055215024017680617005621724424651347209853962454293005678640780416651021707084268101516328013339746285763853582699951570014039259321408744708286211100958802772135965727492718492350513052267425716841023019712265211966220466341302823643118380838675569708680008506834549608222892841560379474758298924678590173315352072235328598613628658952496197464191511229837242253847806143780754141341521697704698009950810618885752378663183390718246179197400928689312136060578222257359207596840098404311887709804486574808140670815094960342547387106911179631474188235834463264897738015841345969983160423729983090881649812564255080136119909910339278886725058830532289450283109138020792043661114440727413743990329394060955011200442849829112713152086656996365033106969278294813166537102358075791471383515063603708290451874215024190407195321304657254936153089245336188162255670505540650006524942454388430814703309800110233233493032969072855491817186668794153212558907112679713037004834873829863255884239593935956921675368023311752617553752429447021080970275637015330642003368953685323061183055508573647844987432894272158679247608984284341598704671797390726237391709950480971361189742552839297337946213959895666736557226255969979113192574083557250234729599502268376762029339506011510316181249628434962418057254622287798485235697974518816374845191474310526187043513297600534109219819386504001111193733003711264448961085119432635152109132098139142655497675010829530672643710829473549965970343786170477262924272147940831701110044102709940606488706631425673399474570895969497503293894293536844520859291098202775939724471045381923880014102256217168344123776042975492025127332745179573841384469754754429455098928183782933372422885698508993148652753166809774621974197890339948163559189670003860720529991685810567374203505534345281186039522254169486102057785289242075551214825175004834542402159497147301683882450787957976749585416492019704458377823651233566142972900451449061887556515332867042866162230041680001521692527255447347505155711346128010629654130999841948067117268595399839345017075664638898447112668633992469190934143760085957024235272739534785610541889519137082391910528388103562992000854100429742881931359991578404531064982958289524443508441622486150801028631010513413867209164803360397550341243993849688133276123889284825650035013461208777017132999032023677509633205706754342536379197388365895730848212830190488001004074656061449372310311153738206171184)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [67133153918347054357808977606200675432,103772191964962488841745994922711751198167118531694,170160981231630079411687445728223579340,253227831943955199952059582764131470542,77103094192130148485869076038692785366,20771069330304234707281545281293529,93546631938830385600094208199734269524078828113164,3367337157157936372267916512566,20771049518422588849365509875846471,2416686261893802072858671467848,17850382506473969348302610126228809,93546631938830385600094208199734269524078827949432,631625224633317973170460694487459376156025,20771604154251719831240162710015355,1862006902728504708126409936301,93546631938830385600094208199734485725452539678167,77102282648157994561976102751235100123,6277808200441024666304282146865451647281618264941412109810,5394947061635493120606131678645881033127913472889889541629,51426627641823320155039986307211207417720265878172255799365119]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1298778856558141791266696341904865563279799941176698996127024010171556219879539925009042435344251469434873775650172854779131331693590308747000012256695743821651266061949804837939787421707497230881153718270529889369204800467040540557759097815313945610198259883704611249289173724624720897344686986229852306118212689047928785389688278783647840674785699778744455170432233464740625222751705766626144306437349231309355411428441561478003897779155678652875069849030803997724312266965660209926823842701973349439056910072921594392771622789193941591939592033155783010421699510929634812775517841829887218142827620022878159162611625232123643041456605689374004606234425270453806209260716241237467704977121685025614813223844780449243416985907696055412446612081620259321755606849091893427912957573979610503413573941253568524730365623958471132268585529928054176314335218032017620931540716961175251316412166610880227942217461370767493873255758769466310897960704880921925303737124023256592464475920632097342367585276562763392240220270356919005453872358048411888676624971586233630866155287431651519694030313364711959243619309594189877852834352613898999411710611068564317662082635737517977229672977122407032709420000571403841603304680079531996259816548766576881599360749613314095328968959098804992834718733623209235085158055823664560394092544106490405233795719714580328777362381211581514058981276122442353886885454259687770435179651619750449456288967074300484391758626808704966147250882372346511483955977392861498274248196944568035083488763870995845807052443927080961046590253030373857419367393091850495073911732511828555040031118878563958565334048540399772887733398157184495019131002285410685519060303985876585398571502475393380648826854438341853637768517839928963553388935473778174995544894528161078135600270412713293826820517346553763839426264333351103642215234372385419344105252907914015123761493864922789003263804214543037854052037984318913954702986038906043393666095026152118727903467984607886945890352849456862913306526950448912153311680246293052907160809238817448648817085942315033282159842252940610067478604839573293201883316200394848088160201286327945351390402498270140623622601558590237389050337303689225866108373792765054443046032437095422735113915084779803856518204808775125366404932303510630521679003107605411111968423905738224189731912251601325993566055750517320951170209343486092525837725318755803894596422207506699859274567244762856687809590169825558061560300117185950729480916906210143103316806666718110270320470255926979949414794190570222739360551331939669595435063246403898792085226189722324345502250470642966921680108478973885912332666982619871843210434174767828651374811230156951129495698740488423686129410762374926974031050609790493204828431997725546944458578183394247292638442456167311646241372217599333887605304949685847552620649952330897)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2535528496220573704303095467522,83084944790788612906394100706583563891,11419266594095506054699000024381624697763548833,11419266594095506054699000024381624697495113494,2535528505665306678838478786410,11419266594095506054699000024381624695616065485,6277808200441024666304282146865448020209011480681035550684,15543204024749590839431430562458759520429782580531811072071128243019237298137805508607]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 26694043165469825958899285344899059249499444642849285502882367757195540177315063558733914082837650713815662554084056345953843257913770550903432076269722707775395086472503802396836230032876230244468525935078217802849554483670570734912680545009704960587396118827626290536580792074752321939112006166761656153381330116431037221817750708359013881052207154328158551560526100780046834692915615692299508141415361461949942988468512442209979036292514435211559886107597424700487555622674220645185340930881565971668335837286357461279985817944948259031811020132340360724157968944330729211114064566850021772035970305359782003659926241424001678859038030987353716628671857072271119684140700221726596933718846401637531112808543569252055124447126516983111913492455856112728581603030765274471508335518075987428390131606763538088007494346598798159925379980127669096730059466919538857572281870953970030982313533019414349452073001210414891452397382282780854470671023865696159967587996813666616633740513448530761821713683167998386983196595818724921910519811860158233960030175777533198830753679922624976865484445356995847194870703541590278599923492645546043466017080146359988987126375138413700359734166023640264008673402680853871125500867521598894022207740332538207558263710302671174840833414540863615369809352395580622123113930586106430944516298656066806000035497978986345082115325655490567513091904817784383910850718667894219030835707910884671940858499592396812384089422205006973511318848246120793868314682109234505371082901390892550703925094617321897825505586310098411083398430761753333881295911466391384590945774311038581810681632446743419106407303287176877868944971474464150124921157865149451335030334211177224809456268096128792550924362565626261745108745395897694202074257557691032209018190521211102412055652371497650591084742047460805644124917555180472606601673495423374000213601302497414826248030516205068165361046548803975171273147455157348036113701456284306837202029335766362732570381536157152118367129040283497738084599835360326553053138776974034767117514450889780364531891431305357218266872707679589838371103871645387141025592490722336060908282865762413389480045315156812161105937924323571403377598969572657293675366082981426008537903589324709506565246041724773816890731343873698756867625659314660329434806353258306262186285148723956567785192650178535286337403835197199275777374559277999930047065810568361676368084322859588976653677272346115006698788266845027472918894006725367189778578791875188223559843555104350690878680365390557050736174955422880217354398460507337394573363217751131618040337524275888638794162153885781793442515886913538938068851956377732595146790249656960224609473004805535006635341437717229403076504282897515449625663342388272862652760299640816280753970499972489417614598983038883651697304657)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [3451261556666216036240752207626647990142498743672194505431478315044913,658562875429810504528454228028676507912712211330289718,8475306867102319201637342857732723424090804279,1393953441662049078942749026413772545609819,309517478252853749068025960,766336932559971285467077503786289755373927988121194604,28272734672215468464184888340143700509201285705193154885603640214511472884,93546631938830385600094231171391183811652728803633,137390788528009354700208906005205852454555670860092,30911660032862518527024222683058527,30506011840789485118536478342533472,10142403249899687445942892705534317,766334008842898518835971753575851684521762089669644704,766316468146818090306459118674572821863935162349932969,21252198551937204507051,421286933641843580397716063370738519149062193026479293865216594358,170159196419199045224942597519960854973,766334008842898518835971753583105977525403187399774664,766334008842898518835971753575851684521748895530111458,411420335276266428330408715224015221854604502610648487312149598701,6277808200441024666304280605293376999602040833796723069431,4046171395986761910387277760956017676890441674112648270335]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 3958361060628077107924844067748499776845394132217154025890903566835740512198654215184898747018055901417508362940349834668718765393224222635828574611244943344483180084070121002791245819886491284383076975750262863512626136174018802021793183729962296838930041452439883528393749759319833772647162296147863352305723718046069445989391869187804758107369872764918102013037583834596640550410915815333141606257465078335388468866098603402687597194170412604997063576026849803833094084011285960053540956513662890880674204019126819824998334929267385780823712874277310614308248082340962945306947563708831351688538568976503210582668447586723360324709742551307222621817269046087123211630170154311580561653954162362293145708676877608831248599534021657205111459178222927238606926863499802636032832558012476043700931211482185585516206753003474345394070412935143673486663170362181960856980797382762349320317819480148790315245642553511205290665283251802827609961459581417621816510351808153163175822219769754203813784332886326510213679292110046026418073761092625127819803480557399844991629875313012726121371168428694578782954954784604969022325592328047118874508622212303693008344859399305263599960419873591174532433371608621286140787408599104686798505437534851967211547384024513351724433979345488672618230856919665648060760702061476751223615688288976131511915390458275654424413009755384436103836651358487463551864652425647332385958584555748036834413065881740057362444659450272062769663911094390918564867702773940395839472225419079084847741132491860344586608954090395041409766315665434974420447791970621275488600981660793455839656268807246357114646429258300154786406253526216455056402861370536474818644515198417405063775897020460252915827197649769003581467862943124422144741220632240642914472723366000320058840173792561398495486601852695147352990994743035598004928411024481514893150776408155826505368047096085073321178342956084220581366175960029894569374472271934794193684771679258324790930370374961639811803366844550762551093171199647462979871575589253753429122973337683618433039060634069230918134063883799036758180803158500858013868113182330326281517647680180331095010590404125186556598231321244797237023364649039560899447833251073455422605373724050180295689499540096421492262749386748736337163645041830562026957523380020514668698034451285689161294568429388664782897430689962314422464439486944402575554607771827523712697210183719542144506046503932657983855977469082357372989506243185435428931930606745914426790593538576383636234892221974479737037185034867819901873770924709497095039008946934302557794978986268656410322936505391699651017389884894919782703623366440990925737936112987119446814898626884442602504111257972602573866683349096596770405669852693019784123374694453956956569960820670777399828601381898372986876103194100731411763982935356376395448768784)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [85080734143409798155981513906563469843,152338674418424285179171444,153098006029362289773001891876872226947936019305084,11419266594095506054699000024435667891144512221,309502720425227219986174706,189435760726090123613198249921918980853,297427631382417263764951807,2535567196015630295672784573186,93545918293164085262762319832044875272664143254276,93546631938830385600094231171391291898043785696070,2179001769039031366777660396359,6277808200441024666320233288661146413193369564474824905557,1137492580154390158149041206158892423316357900721345368,421296576741481464351659349762458601154390669675429265409460294529,28272518939975539640834498317682227876272294908594270175890088976854963102,766334008842898518837919102595589595004684624336966588,365207340926676709964329107287148805263790220012835783,2535567187750336007155529176008,268514278592297545582293903406372475849,172091811382375888144123101481473966119825713067838313375945552441955974578083329906856918,6277808200441024666304280605352783613197456223508661982179,2139382853850444941251958297572,421296576741481464351659458656139653900193855521397148340727469035,1897351106025401494784989703537459446785662599229451564878876553178853821203272703]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1340412265669998504421926165924586483851594264389036447498047080177860572403524393567312601816041550664454819403452720054926437399905246202739431186679375652352365385693494461074193636943485105698781296731394307571467853916819252878663597364647522551944451108612188316331437785729481991980136878570454530203852116250333265195233200901760055204287432256894585458068993421146410907183492268043778354235110728840108939999012238061737679126196026360547277656904659504285341006469331526576447839368881721252843173744145164950593204361783942812277749223766049482363954634418019540698780448491643865972276597786667077876193507700358823677725717244842872320049108855534191048230627307248291411011034087167282031428996596928068006004658058950086179883381534717342927401560760826446666734695917152811701146902387757621411091462035275790346956170777032553107044873633500654334163597059544136567429457394150141390693483444805394737619721314587559898212152526595470207468878289985867990897197668472901137029380311124130511180669411901214909045626883303407155430916581158637877004669797787803392402536731788490461442582504274274291621802440017177324457332488686956144990707054707549928318047018603723288834767285008894734912452273645076933476203932464006996809849351233388735620271865191129641115737011758562874424498538659381805127999857854325763148462138207554634188986497512200230896275302915657245447906046113482129340540559832092885601311273477782386145550845703120174196418478222235964707636455898734017759535285389503124225769530918564826305150472038465288096190902667111717773859193807386558061747585974311859813884958324364145804103458222672372250639729237145300833944000689016055727843990187622877947216275739864358580380554427301921367883869063576014084175658233937559656214480790711352686224992645238937809803284504345864238477225879858567512185034921786939359811870392288250582678856894173554764587174812327543016574895354703457545320821625033335928853879332790642790144537933856212481425364712637198013642992603349676427851654691535112562500903236392709413022200053182753601795292823246852005215425336443177853167942149322335439319800020542981749942900100281604611265048449696674785899399913972782692313339077280037695401069159315418508233909472062766396611252383599658212061256304396078315862844304230870254452879458450140727040349089488188712305636440166846530011211780991589940536199226584417974494918931198511021773712852064274400606812390859531254482932408939125012483708834433442385567935473053444315920511144739373484681262443000582117292772118268785811272491010069887450027176136797699170786116203896348809621204152435870260095127787916652324511813567200139007172030487287005138893712755424447591898303421916550445852018539851116993264240829202814876011310671268847836451804957798755492031052901709709395933)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [5575850611240753648523879769216090014241018892,898422552658064105669230614133097665549411,11419266594095506054699000024543754282201404538,5709671416650001142848737898120657590289061047,11419266594095506054699000024129405524297274706,1109322436390870646736185480534,585851050211127363881235415451159996203910781180545266250644084119,2060125674902756558478847137176,93546631938830385600331921706367178155166690334193,7360057231764412577181924305544231569431254527]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 5880931270368186132755470546893508523397942937570390414685605654693066078166531566302376101250783533006534113659403438863490121406054004344365812769829180777765106540953156871843443330414817833810654636417114058016735898767493700554063879091964923692561010182586218449674642403704731441674400923845851553834373927602554172020942007951471162713733426131164695087394830750005528165831741000900669871750983555046888163863283469458219674610125704401879664874112661260790717578437059119685859455710134666442284701245212938091374546482791482542935006987844222289894872866756958130406133882173806980583746845615279723303293443741369473768134211032995076848325973737230947388715131842223140069309309779800994585455860092980999695006405355092390337738080105131878019672900453526306800315591241460169392150384250038952532572126110947125128584572930320374995793197182852066277561246551600389623948535975321981856540196562348582767476440421261325128046937738727975949728380149745831138974985469193708867910314419427421581179927066512625686239607156889434241357580798402913593657976957938013565594660284999728957942551163699783441007890246585494046696485388490916234589852372463780322930763374887261937201289448761829391319271956902205808167477080655269052850934815532271143663455718066041831318458947280312265083895002889795878313553295572050507664652740716729563367459545959865744137350738465826384121413099809169087579224989468897743891516279475201343097421677586028546749009655910614331355006675657648125213528146116200562118795845267096215324731072625488474989178980337089823389835724930279855761090632686141536591948253122183323878482476317394036371388636131737828618656247769255366616218284004109548359004490939211546580933397205823610888614021536732717505160159017330706038099152460781951779176378153407820678053348055694683298591103544691636973493815760938240404980631465398208837636687990188677345948500004147227036094448725154434718827251132765327588760285900966121199187439655168788308967173168550277218159079027044719730215718344077769929154713371575279715821221347842117986135859615006947771037991680054486551870512448782058774283383405872614528596371253090427035781237759917953649857630604364076063095827551080367414114876656038326829451952991568486185483884771777082375943820018288985447736331422853301626125508694735580674415466624256359320831522235650633335351735395781522777982282036971492359130929624124795583879103456134253877277801896014004049412223082028466107682353832670061070453992889059582343875742806878701036258140128605389595640009347022114718203401912706697957945888078553747701280376107562696579132158902770604207325229323001562931052825796498723905763001884608619557740899143763127450551250513159549963105077573078832539609313626850119379337828)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1393953441662049078942749026382980582889137,170159033219005571672774905351683987122,41967201400716620177849873386868561299739368588708470234399286151382455993,297427630301329053899773627,309502720245078834159572733,766334008842898518837919102618559923447154114340771674,2179001770810855577362595993437,1140438963217786421557069960734623365990218406493476791,1137479425212341155096454113784001179730163283121821627,766328161408976267308874376432081187091291630541363157,46606500210747885945570254993094525823505076930503298975061980,2476148492572767788818498475997,42076496965257441831032665215447369398642863837375032192632285351050532857,268413999845502403019167738,322085620552338279899561813780514285955992270165025610360548842862499193837567]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 27451360997164052599286828577665210874315226269073810146883133434521255308846946888294129477008659430333771506549076033517382311577888042479204200724251763370639287051635996494851388219155619173327239256124839011770138645526626226754305067426145082137657160822430583927218506416831002395052602927381285833645551096901851075616325669647729750761003415537116775055095703545833835093353288227709085958837645406993211113873565487846184024017209682779004138689177903407490807586544899279010861655953331828891042345051797991029760244144138325456107138053640738973310627619831322028274525710605147365484452312681086397676138662167577236202860930196234721063059213510149372325941431452026718495798981307241428831982283947327970856065056810860517015904196106296134262246486321596167630469848858808394783966026624136485613430257364660671785029070621603760590223920641843727071320440866423398737165560569520810391373422507406880012980589548619020675496941020553242158386035301241220564268549900822477547109533148607567984482655271314564073950634098210600518437857909928242378377972577617321409352977116504635185146602790601798228273066820708137262094174567277397198940222027880296386668000938980867719179044496415675578160448410958510559617578730289433999050908235294552274641007276410769734234759822341341118207798393069545414616603957476413233493442142417316114052549134592937783839175628232964788791598621131232339552349396390996871542247642380875246289578706692645883440189102232176938840414997437500066956276990975722519116960772464707838452712107126155337193840367552461360189863482839557291175034896532266998201224821157641245723328505851787913825444789378654484276717340367965018025118804966152627230445514720047519956405910997824240144975485542615528208506605307592935444682618794067514236894760705796109386213389008608441278425154664010975602199274436189803628790306290483834883629186901593256958230884924658395716390277882280614843326815470293522097726461425397886333280980446883012003944183805327079960939912226613867851484031705440980022807993741734450529181812098223145650481014662159556949357690732463885773567359265225306358396656440703702397131231917331119254651688284509061474762965827202160794522161072766974913417190107841963552372512862399566871084507283399993141246616250185414817623066165515774115338766715592635318468540016587891695122096237986729096343253123201516704430821242724618163378920827950994855827449042555065575631225675553448103177125046380383988914576536695488241538888575323103823430212593767850978598306344985777954082554857039060421106712105386089005706883011423954833101333264180055025158734779479174932942102288103564636381970578181482021375529145862523152774148944944540015259663586252153237506657720213153278312636885044210065011023452421949241564268394579044)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [24015403015424706373307690266449985,151283305238581705418676592783529057028235900115014,2337475026113467217346948257863,1197920888089198193870865897149972320507979,17850412250894281176711629072390352,2179005401720385093761059674321,766334008842898518837837972980145316747415339523791145,680629208377663285281726134056453720037699,295010370146974804017305924,766334008842898518837837972980145317197819284873959865,3451261556666216155977198232066868555103178661845876369647057637267952,17000250143603609613140779784530770772265113246869200481073109920898830231242711816698,1242308562786976964447157234890200151731109574183541247]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 297015461325156344557771222399699186959171668345442389257537063226010258527208890849291561133451941316251648440243205222300438276726364188792168178606926821180887751541911793212641197745330214222743514325090197567835038220110645252759954170945309587336508618374398126578286484615832783847171717708068332704864626981023026296122286230509130283621396943669433995909485043558665083984389292966616450736015003083605302775190976347736190530145794568242362108535166450867548142429450674953410003264490159472717548903825339026738662648856182320827358859701284367997403572460518497263854724626991989616083039176360757523296636722221461087891629210188959289191260600333278598543053822475750763366000225080466777603334387289635809071436195609253704656547344940612588217642382175410342819398366958373809731829439471621084607146732132214633520051071973340819460146670207226892232377814128358973200673493694595018441117437831598385134743709014417399040900295977930305016349938394037097674615286141194179050383385768210999925464159287789650073981417438561092579769678239101845241024382678512817755311633739267601049164735352841767079460483245650763507599203571068484195475203193934084884297668294037770772286229195055356594381463509364863853000640642187292509151402009560782253986906769361227294192568345476285603027810043027298644016387899552539852018572929157953178918932742168687165747667687483002366979734066673886604645998875804307326486229857349919446206562943851732602720053459914828588608614672226919880523080450511447118627437222575573989794366589861378168928566304516764864976818977597752807661078288371429509516584331530494419669397516755804593567802387010224003441012185798771239555841023056587048164279184123523967242549918282844691051588137251286979449912595265120511380750885446836999379600478366245192610413975310347271631456906235276346830266664272527064804055998243951019157586509012465350936084680011579604440164600649696856753032259329450695694485930617104638356489747328991870303459273618957955958436623642651480820322773339536541067464913006034468096462700825694802260368692196815850486064101171328629805443420846258881525703948727442015789149814035669594774532660713635269631767528422931815584741599585191729528585633508018729513680439899075778702620430766762087798760146804674709469139589455441529780569577300609278399547948231982659396597788607205816388845591311680586443364415324862308588675401131337056088836624310846990596500220729696314604405708111568130141568122285758553002042002497639046556016527115577185437984051691361352122425273682371953760071893955018631307812531150573688095328241877772594743290581826030250891278994591480432197790837741212423012605496752773851682510105596827128801980874684744460743380825314299598888818773301410570905510478875908002570258896726365212442663720555675256786)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1242205513897801044174564061602544877418316497957706241,2931567750906066000234699872770,374776154674522877107853828,488424627460173446358620780,93546631938830385600322018186052895110768474086046,151130043656596669495827103,9813504009563801032940186973776357207112047269,85080733846266708632088552369308719782,13738653001053112744874765265728484009644284587,170159034120274279666409493489099496108,6277850104615970000168712711738542684379083156900543257332,10392844243889210828798121592992052223313369847,253227345304784873649711354735586597625,696981373615817339214514417382540073294586,5575839708911028181287051991556624147129457410,766334008842898518837837972980145316747443926826015612,70122125260688719151127433,204716121522546434678390567763966712735,2436527156283789456055804386246,61873392512171566633031868101043419481146243181792616544132061,51427804778012874066489906582760246792067234306900115581721578,5709671396709065870327970445148577045553273840,2139382852079341337393727560689,1897360154049651621885425628473414400661686860327681948776438329744257287899995135]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 350953530581850393550636975139963743445732101169296378757230007307696656616043973611025401625051523349462853746086999791003019542153672073963352284402985813548827299729106113813870347759960783595352257958889117989084437422819444181031108207834604716227233427850936612029189035711622640579806328093445264935952433619945638035395311624040665822579465895178862240833883616241274626251576462499324063693039989588864047920220305896226467288457967738350615403975676865522863944538610623324011155107383320913857891280541189400965561194356763325346766707604912309761958260986586493179178011513284446136071486230357340265116598814264333556644425416444897461647928602322852476548717070933296035710468041231750534460526612926811574427676443763543920617894523026011098636804886407314010704372360741909370679849331922490363230855910849481873466247760258346665283915602220644209411455073739089534339601404868724832857069477889414513862710443264640063277742949639666988498730396062418788179491945466380971452652765512832605828234689564292997203472516972572171742700966609235071734600240193026630163927140236418046236559425843990267945296553022343920345914631417159259256253504731819598864317442601702057064369381029710618622925446840559789804548139520403895437737052205546552920736426188432822235215154180030460294489518022104571866845856304723541556820521149155722953656100833601762192569473850475012439984828532647766087634759744213635483379231884100783430641815135944263389730344817705531097187121988395505738794487349995730741972460859081371037335744250827725859451052247517697068641423937657808286806471253934846014213593424673380163450613752530365447845261582761827063754184566602388899129834686731280464501882331238664443941762283022669696427610422615450544267324436105757901861664814049493714151171573553577433662967564727219478857895150661165061291736523513865328405676004117419884927418987715234502267544331380592253322945190829029722193909011067339971160506612922622783724241730264009522968181718436549424174532551652330270851684739830240912995161041252875373377517015175657688326351462249188105248531473763166745268659925628175537926007731043505760239863389505666070264300234249866367161144670521215516968550880425385114688376761504185996539239904452484212819854197707485407420481818574475792728827887333701132766849175128674662364378122880867103203287788512029397197402935752575181145705044510893242449601974132387042741956812204562337174026183544940862682615921971827115100567261859637343535181868105921453977959812715794985172611140938276398452920631405647408876632782701471296421805946205773748700972719766241930657288167512038787190711751909617057726828792100370262164045622810648020402570631518493229805606683111897525408731899961277759378875612103643826314131425943612850486107450531535005499459549421863888198721255050672203247388509477461861408)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [51427412294507847311878320934170136784284684389474887650794616,1137479426461182884219596641289997433801335734920993949,5575850607916304217486572216927853314126961828,93546631938830385600322018186052895110771963747539,44195406337895964380535126932232797727322126428853718647200995,93546631938830385600322018186052895139361145118194,421296576741481449736419947220049722324818586662223153906634776051,13805137447811673892538105582519127207527631756460121384841594502197861882,736395147356214529055085939850732909971243617953308159]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 27253987743269041569629033949897173450184378979257785393039116563449187815063847915487876609164939459121190507328840538377563654603160222306175348247284563451353085989194625865698791214645557716342870381986449024947366319724566612688776244265788966769341231332096117978812025080919815865675855059175911923213744726846133122768910094403856477500299818848129068423210904554593225880498558672775578551556386401050452829668571819178460713099766714848119782917023457763641441781038955690063716755280168078789608339818710539855001224618299275779396522886624543649839725403267937593765128542155912384982372360866262776507226007316753473725997124602997717471256432891862829308992874339077234379789345505437683193353327952751516160723631329675400405553666221121738084211615347529455967647205724256783378426733728333675260889787373349537393015008867952380049969766159355019711139995838043864003428531641072404018974347190959200948680526081572633663897035379909608030363863211801382379477160889941769486890666678914935579053918001038422501497045241608221503406073431651955807038834566547747738401661806952719946917155020579814119431075816187757906271067464798183958889195833335193026851354104974143054326156170068298723064395728031833177415346120796526291398683791267274394062285306611637838554771845391894267677377397586629082834134297055391391906225764573966897779667318670576514351308470070039496123654054858620764626779795821963390222959195067824780930764892537580322978070433654507258445309632731257826904774262458287590541162989471699520807755710866973391602714237608880816324927778611812035683370733389604752324856310868898396003713295010427392920342936276531630504578217411756191100931014879516963505260863864755713075888594630838912939849892410672991100251415323064051735909246374109822699551779833674074217743757205046028595710511723201673292259053743768965477566017153728996669492830313818271625995142470244773208909995828942219257627228117523495342017230005199687750088758104151013175354616265279944826353853717400036974667741160408815747332991084788967630201704699653139671268715918044646317648642753206957253946070111523209330959918113038796113288783561404529069271656705490659068676616793498732813719568431081177900070983661040144387205299745251736228247047638044066642831233792933246237906306554343471370345405879356805346698389814418953477169099959096115462399875734747978596902742764148695555369409555344618664021970039418899381125040643527192795620189692030840431682735940881540017802359220335618603114795915760502507830605071150784851111802079873721622793968731881892368794962458755270949363524447647107779805601143887631625943021109219820361637675602151761220449921330736638491180664617257227427774070123375916207615785826843340577279738863611314989229099188061399829996151881267971593664548)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [11419266594095506054726808860602160047700991543,227296503047535763047472802,3451235222164860161905808886154740269654868068133416929880568087862951,1285052448476271163314509873913314495323816,116066324010511269089304321,5174295620926242056840973401570233812857282318,921985393292876841412881858517276029374702012777258768,631625224552188303323635254974906223976265,736405374209956137813145570497959351589041920875192139,19067327104462441460221538898730830,93546631938830385600094231171391093737459010035560,27666474501111740766217352133107583,170156437654932362194961346737120632709,93546631938830385600094231171391093737459010133977,10142165548485412056689445037563884,28272882951921936925505109375016494012146403993406078846187640113936883711]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 24142018009150076567764510756450408267600774186844020372002670080443787457825274191448594267202464816706127890032455383464139531366732699156520144091234303442503304171998056585661373653596478029365901002440305075170242711609721310572329082640918436047543527985196606679864434122603193088482229932886722395563031388916078085813715770771888922881888289260830106252039914097040158310192671827443239611602485918208931577602494675051026616796881338858838153548706092994688140784748009707044126645003505734616162077515599002970096325914869409103111418852767800471658836484048153051582107541918918644120762830556443933821829877573137987222279054214892289069095854657264405415294405088606195910327420631034855016689902266608699175898130065897839123341368066264980976563072854185384868302049611180417817578297718264756739521081021348624816142346652565501949980658350013128404616053544218011721989080441119454297782126479942424457626238314605687350390000342351248122887523385526685684208652469697277045112382755990649256564469593843329877901263774502254798118249062136063019992598128175702723674080301153878263724540058095682413284505344458503556502385720706377516519827765083504336497533363792840057576530946445935875978882534069031868273057616455305248668879251696036707915183685036129228651733223934715044980523653683054773492885341041868704592165316672741555840834984037601998610994824127420919205709967804705659237120534859520283464194933021958380162688968795100319529377067544801146638826153999617311282023690488406397064702764392073528601896109436510426985480326421944641246470834559817101889066079190323760184824386298836624935903684175329237178686709435796357796323043361196831547688901949855843239891984611615212354918391414742914903780685921454902210595668774372919301721322765641386359751771662608177985906631317559751474269928601320108749223404659915079513888383829204068795700039196836338385638724048752936405696188253086386370938595616113468251560331565224693871063051309202933407300380091430752515667604810762602482459344071586791697166950237730228826794271720961327220705103205725285262335356487601667131707783480053308040731911759479945088124977698192593230101341956217246517997188549268468052378705284886912077728889519579950600626139439618452900927814014196820030784368654982891472541156343287375947433051600669006325265432305176602538797757815184156077045597271656911652124063173045126817504796723335969489026505116729079363306283906550476362513764536553225802508673996938628328396368462739665096108200953546929046151968880007991966053874445132273177375146950305315892114555209975819392420987786023245355025465050848664504214817881085114717711107511804501871029775112131294529217558594069705262523766069660208102349261273033657573615029848486975293137707276664799991795069030032860)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [11419266594095506054699002828538951872248438899,2281383927181388070631186588430265647816834,93546631938830385600094231171391237852647086022798,11419266594095506054699002828538923279577407698,93546631938830385600094231171391309956428129001692,93546631938830385600094231171391183818255167283511,3451261556666216155968794330016048233146422540170801745561405783171390,93546631938830385600094231171391309910244077232607,2535567196014477360970279707104,231611126074006022326491711900216617857087465871029546853713737736592628802047]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1687498073234875059797453685110241676332021100897563175950171509835741034356298391665220428200538857303489324115955015290139013739947323758651805623032821711854279752492873996503152279182824094300922156196537874906479178051489551180977021274624991668354296294862352452930204733554597381215760654800735589142252679637618033799720393428113176290774470077739079512207042471056877093887745084600627457287736932594380423882872088550546796036745871901529870440157766269979189753189557192255767133737039077093455408617087750315433058254523760940882689868612979180849759276002094812244203111228387826214613722174778006477945750060875997865635655195053377495240391674855328503317509477442417884578048090271199492432958464168916123657762699374704372469039760891104852972450420210425316987395810850328271011955014696304997420880638307129383726469733361403798032559227462095708944068445498842454003616989189711071382181002692683344893457226493514651376716093729529962570516330958076252870197471246971647572922836614112013568736743906816222143447066722295178445809057124404501563201381194525232393687036224058806245267972277863593658273837048885828475025187229577825404681200842495530313039357640870734313451717431836486003558308333223119524040817017939666151845102283142882932103992484718293499077823333619879885226302366188571582298123261869919949704251569981346984384657361331530325233819353750964923994014610051742516350156939228367659781228186012213431322906907187741936524498166611777855909209562183445935693155429830309063343207052814020479160480057873941038390903414882275004373232198240288050246752462446248542465428449075404335193054750016797250010292532575455339688636688051339693008519094319573254296967920325394177714525798178368347372903635648093634072606929640252438321489411939665577969616946081866308026953257347571192672073202754078092051542483522751052154092400313972608394497068071187416493299328300170874487547261624117466600757065472510827888454881898056284154347640125870384336613620395015924127079627187732912423872516153890263478993439625137607521725804841927834690748938732030756178002248012877470834005880470456207729303123049040968572476395506023481775955437527605017837104052356621302238799827654970205349000875372579429932256869870442322133747369844846354184461061551230866899627168961820879946851632742585380131852698579786053268805175934325885387865494755712210466423899209427079415374213476949773688640483246540949218095636496863141679380956283470034485830080633535824613494615435178388989281743508139047391921199724633115772960922238653063473059911665276989203369469862757502783733245305738866999486710134281748646177442450348744299821233009160297598073855869791880508714515034775599560043920757491058042106095954552074503182166088525056270759128786808718306708077967992156356455574474320674464058629825)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2337496778513196106977946919452,19148773634974776060137823147418141,1393953441662049078942749368718130282914428,28272734672209642749765207917091683751584331910799279801896234965750145713,3451261556666216155969890589945059133416393550167306975265846969393847,51427804778012874066364666719131311285274112493222784613900992,127329077334508249458491224109420784212726040346668065249249919787388033456476711390208724,231610242434741393406076574268579825296517799372675880851257528314819582386913,28272734672209642749705343712829924421611709960863036677829721903208522477,265976963484319307742864184,3451261559479142439996139056154276458856411297881695945513421082354527,3451261556666216155969890589945059133497513285061599265826446506877808,227290451452616879578571635,3451261556666216155969890589945059133497513285061599373919436781544345,1128498498632066634436313638916379792395079973792801690,2179001770810441318756592051099,421296576741481464351793284905402726197585033913787808122030154672,3451261556666216155969890589945059133416393550167306957251448459912134,3451261556666216155969890589945059133416393550167306957244849242137563,9220259507858030270402651930716448930324413979402867368935,3451261556666216155969890589945059133497523188581913638940638247281654,8484278483796145372134104422858002454037731193440931865593,9220259507858030270402651930716448931652579576900016202747,91717703049368633257350260451722167587279915017215]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 34759376468283664964953485903593766463535115532228513138884663809570791288075369452861720621196064246538076079408412661273448383781918771242301187051303111003994553332992216362574265159298758787331204713306299759105118257243880266252979110648182329933748199827641208437979564825571573545508779091834892513078720045717384864046203082478022268247556509651487028518294042047015118587291718578997466443336684731680244278111501595604214849327937782193331388668142737866437241692323799756541540989752289805367001574722199406540731690360794309161610562299181140778200832726206046668378550150754839156481862898523282705991727764893282659480545605590866082599676549606396129727358557357621363770655588445642254558612665353877264024421103998918345356955964141976317762941655683850629059014016613745666107327271580181245617279601705796863975015055089187426701257318319197709312550370980094902526789251127488142105335492076109824508681118883840187197613798608779034795720605592755208223307569347366503364670633611111886643836345504028892058944397932446840382834000197489549608546607840570865690151538745965287105254675336044744943520192826511607934227454739759513606626630738582234576100011696774900723551049386722544459508443820695321490417561200714560912088772911620814672330293926260876454267595996553512412485939951771197139362912431334413067147599767117865730169575058602391865557580032653369634487885976083175196789843783898053107084514186404714752484507984363161989161520393657918590482953348722810569795873299721945245352152227986324085201267144450559282245711262635264115801222543955528370990317519307217574819015597186991529659910288316559561683558285210587986582206262001426171799652409947012076634070676294028632499770285728905169688565811555300099714922370851013598199702607794391508037334410512690772756506186555596462730618394186572468665678202940254296229962760729560128940957719258709776305246635987318284352305016157041929252857723000873716702532507930207127708705668258362186766591490268930317146404400256109044897859865505371798299483927867353489191427080163608522360571576667641850799686847706945086586237833172235931827207373621420389798347029981576030319720780623929900438328751320976669799710373132810833784750890501749421880513741445846527632651318517661781247484778960963224091022594359969519427621216066250027742401212953379571552193185981385445445318802458138291963657271475220341720784946691359975484193872790546151490477480097122833258405686623169360789599032827374987945199032699126109674059829950405530512319579581412290944204856320721798272998719517488944946209799870852936768253931433806018105041662039107281344687376497542663308698567079035634437928039224317833601168537903241628777745641601103672802884500851883723869168777736972665206367448422070143683180055191627551484420041907609756808003154814933467938741864)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [28272734672209642749768201072444937444084126425804650127780299477775442965,116070899361494499921814550,2179025949326311121231114691608,28272734672209642749801125781330728021702105669242069511199500294131967004,421296576741481464351793284905402320579119239629860957818611983415,6277808200441024666304280605352782404271582565683958801471,421296576741481464351793284905401996030839302453652528424771445827,2139353837858517594419646719044,362048769284038025878577952351896303458288209804945259772383224929,12008384938271934897371096319550563,2139339323074836684206376772708,2460639806474062990033906928781265742032999661253074439823161731710542652296356971,162181069620787237372447743574250513517,231610242434741393405512544072350975457876280758417254939776390709127414604950,135411646656250860905915684,1822462948466465548532703847722,766334008842898518835971753569805136728093908123673967,3451261556666216155981582603043705692148025141207984549488211643917691,11419179460539654563623184779415498994584806811,51427804778012874066364680676349795487696296632027740529649082,170158709324422044617761490575265916352,6277808200441024666304280605352798121340309267186493318605,6277808200441024666304280605352798121340309267186493220345,1393921535321975711849123472102633434277372,1475779287781467531123265267197,3451228640147219427205792665550962018862534019980049112936200052434431]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1839558490453149702091056062717962937336399309293584181637995636621646435224694033909607295899814095737087992341211504917925345495880503173359999253993538226367840601790551371908544521459287242230549089423952568373215784892064695718387523609971312874852574402095837273226088887897281469620029019475395694265659536460034283604012703154507806623749564346832255105182403881511764500255972976864489267022331610430691073771607429563810677005090203147569815703321364447799087817257144104068866837404968429680207898755006767278197312256704612816628408908893733051128534701205723888374011941967151278132279992625110316310608679535365207136204651235456021579016745618114263606554617718012724532349628392133972358928127905635219054002377262450629015149711234243292366322135317239781687708705097989372167016262781015454806778975819137403731933471300953799627287533381678459954566401186607517397918173669243544592044945641446512844423274369766462427657834421079149981036957076766584293921742673270436237392129851002222140053106981301102686285984985928840047860489193276465479707265682309830314791527897915367191645043182215613534242925298121297979729161162621056132566391780337919859360235575665666231701669946969784765216715623741624285294781169077253629803008691930553423757007549099578239402079015025622555120117741006660811058157814616945130995303875202606232063545414188167752401287182556717266383406332352020945445737947709885008032470663881143477854882063092855708047329524840073595924639257610358920410473038193599168030975848202201465128934859885902228431560655433322349282448247871887706505816816282120462676415474694158102191555211785984073027328571443031168175000365731195515333807118632548151088594621248542874561956373088210881361874706889480370101974768622087523992383658199353887195019353301808919226357940814614311782340519936192146442268933368676570180744448190426808953964549861809868535665455566361375410231859201840885167974728653880974581490694762492036951503960695420259065783851848634786693081341129290629631759778338951077176726966124240371801789565590012066788158470261797625136402125892876847022623009594880483852308317244349241248762690381731547102550136369023618645482633963295030385705152050457392767581547590660249162389019090012151623864395383719466194357256960429627552817983027309356458639858023060110317834409487065121933164435567475713353985288731367169316384717879547455166755083911895549725792954139505092777056100910069141894789353935469686108637536913415626059617458518275420062496691059127834690319611955577396483692840894206834736620052374185004028915953762233883692590113903340431128203079260778681319099365892148910130844924298209628914589584228938524374510079584457563089192962543260650767838078740677198933077116266140456348756548572070015784103979566599111541163620682628028988141331723852114527275541334899225003620433)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [93546631938830385600094208199439103604503113786976,2476146073244380346102701581927,3451261556666216155968794151506627512347337629879870333171065991096045,2535528502123531816688392890098,93546631938830385600094208199439103586908779735021,20771049474888862806940165512521713,766334008842898518835971753584314165241028105150556151,421287336063077289998937569576297759254202479752374705310015711231]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 23011000680136550108208661088374230034940818710874430025829253540290283755747577966669547390691491879111290010881406318076636674155612905203589142254997399043153507102022225434981660210049163097945261513153526163316517580860237396698694312450898017078213179555778587678792871047242731556086855943789595168203964896498031607061853198041164669417665036061536903589283996467050336423707435918981740946788608561829565949550623466943721264961529698357676950274348693191659544185645794900942737211542118471853550575615744101077420853720606502133650775972580628979898040092431975720850274960556232206491687761504086630612735734810522519000950535913983058861031899583223917642743370407800677995992159672717132839040647081473272448743349161029731273248724735694597301329260861746310193298814698951405731284339971558024240633798363768551882839530193517640639808551087289428340429336258885254723705589195654784046664191556883354780207352186976201486256329825670270733169983174962941801284480934244614200764420025955698357990482583667424413232294295695690508378294090768461629581407864095722011425415762987587104447927118646657629134444196771154876471231984051580900020068286772320558620702638939140566197861574126662502813693961632096945972360214043890228304112870984493919073876251264239567026323109684667228550886227512396072658876813834740060549707728439670485859638513923794873290775613663465447482196814923351015436107921241860673598593572171169692956158824635286324366734837478743297675257355954465434792142548417097644403554572539606966285027635135602858602411178814887311800305798289074006359825837833249214149315704948485826155315803943369323176317139137394688070504506589981501218260296446500993692376579412838817503703720181098252447109242848955770668045996982289245491696195898361227683997268390122113623874555588523058975313083874215946556957004263873749953744036057190281864739825524693488426172259273966081351861515588239237215291594741796106267605701568444911997578580598223378602029362148961098243865526245568628802125500026119510039940779682920385441940968634689457282721057599966057257725254443606314059353956490188601542754102474367972367496319019070760323338588439133912926240813343873957195632114784247637995183018162941217397681739927466946858538663481951208803514712094001165233225495512033004100147353583869389777489818599637854359671067786778319153511264910499625264398910204409462385510164542017926810727879163408305929432811657785053905379164772929882966756704813693895333857070418015016164845066680874635621296684684660029056254604161045767661441006811840518311549259693079549262722430040331807216162338623787065811435301797086426467177879728398159113518204305083638028287426327478968715105221309594576616419994170037546132427232848264351317200963335134405984884721)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [11419266594095506054699000024345593699573852213,93546631938830385600094208201062417065395220277398,1897351106025698092045937588809359741704876141951086584748206242697929339156719996,16994507336250197357421218864364076803461638527,11419266594095506054699000024111391125787797956,93546631938830385600094208201062417069795414796742,51427804778012874066489908577007888660303232573889986643683797,127329563001731307326753591101217103275246882289053911484319990361615575128512318058162651,1137492580868340717448435778421321159634115931799972327,528295529852569180673123713757310888942369398946465332245361110908434354533233397874991986724720622180161698967284223]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 3034349104084716797603523910464889581197866336873829306425575693693557816164370759383768714970726373962298660648658173311606246565031993964091632516132542018450298230986150083935021674040741640157480498355534692373085098534070475706270650581907756500691534674128075396798001005600712607321328630886034677810452871456096797893875517064539052255751045061726933245343940035503421676185412498590276373404065460683367848911368113927192009231260845967713154424401857329504102628690772156913585719770184534482741820441406164562120466730562346065349333208438624115541570204224541140156852899766585630354847422797307864239100657100205603137867342282476421165843716416639494153564145479098176408039020209686044583729163923858316432783000589873547591079093780728681973001784857080293906882775753434794578102961468026783496677047499816315756209564951036567557809486688108056844655474906034473645860682049603107985513768581569499788907383663287110723167557035495758479751827753910542021810078605431155487558295148439127027934638076466272359246589928451299607025391693751350811372574308670248755533730750896323091566740679679313409537842822072406804485610024590152073297991130004981012456212358640181051818174915492964492928973839634774017141596216540873625535907465491255872826492678492220848443628966453981211192071941063629564620838627689824787491824385876927169701666789569005078213964234875327329761528817168530991524753664271196740074278466611689728397642166891437613138034363176251214951307225428812270863708114496832546041637401843122178199598145782652818226002442242452662010434615272535517293384875621390727226421158292477725067171760981213321309693362950180962417293177938906915494555611397217835951974308438672424882985634692314844149565225050277716950919670706790475488647677646564871270863466515025928902143905136675635751464245056091292760876032155314312261587252466459904044260206229801711715562719224509990601604261561599525659795551224088623175658614304553878961991532735699463595520557461642866119383936344800229857480907284051341724444308590043191487462619087646758456351890154896678168953129596127393707162257260530799135668075777385505511541159546152419947478623396241247114863605912793077182836392881258885392424123930553591536719817792057052243681247922506221262596197478386335264625762668362906993875545586857172062474769620240755246305768102461813267339795017401814990919478442822588144418123467086573383449728569884527457664734193029784038914764308183161981221333158162680960022594098292367886797025378116899400765641122625076739293660469792310351590854896664113030707908208544195736141346283111684027200984267959923683804867026461722726378513767457697101282335897485595565501087963054571854174304147213673186337510781717629767437289774640057871559217743786737255192322099512656)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2564367821550225797371115649643554490606725590649736238217726023028670287588420170,93546631938830385600322018183248899939572074834676,5446455593737257362794623072014701850194197221170148612586525908298625,2460618095236286383940475068118576169468846884967455891133833601864316837131742087,93546631938830385600094208201062417082989554330586,93546631938830385600094208201062687325355475626991,126433718755455803719486925755638379713316826868721,38654444136133295437553885958128281839991662582391874245627385425901087731,1065609348234272014116588729079713204155352773405338613,3892205596385454079503352622070,2638463905802529793002022058918850037624511491217741471201622312312731838041451516,361888491113388034751057021002591151655589838154085616348687120110571988773887]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 22127846328998849918666221770344930970477836983835228706393965929989399631539831956835520919133049763966166376023187244967722092844961981618523130748886105147424781689926124444175355134971048033190835869233978953124212629757402800425598216456627786692495875441020403287310367026425187143285641334415063385802155093448474939083646693151116879101334168413152553866943970109921041278000345412361943383992570760672980089157453988996828146009592347325981089078201054084262772345701428206010094607620693316499824998077972996182494357941615907646271835836019534623991746373098634384115885458604095868722467451350689578822728365459402993841302071929279066701185642956500607886155449730157382228928393311931096257675801003291217029987949852199464709725247353757049377074173437005051795531871590602189116829203704989157219262803057489783822667442186444944290112256196775657258398349571741372998658989067922543567216836816060736638388262023237646701451337508362364440414708616537918102721973292568490365011162520531919528772500984736015594215352641647125053276377477832439644072433552856188936121863012690791143007211494966172653332610604116330486365661919762891903594783116057777572618605468683014790004076676158894108776675030074129435353589500101861723429937041281913829105974975751221523401048201974363774611720466362208765155506726128651485251782027756911530642268732832911564865424777191861494003912426547626618707096033928617967483026225496244269585285393272792204607995788712663666931371258990474762676869395556541844145024129341314822072641551232292796364513797046391447537524431457434413248912839639503972021023757426537787813126870172920566866118160415129916234414198894031162654964614163313951001218163229925102396222273300280472228105989028413556938214936551038702404834542900208735488173942656260558726490357735651251267137439578202572722607277301141739577006622929802094597604436738036522042236581792206543831365975073775337820796084940613326760796194039318976950570655101335747989314748423900231949717542855880991997102096681972274709769739203792807944736685418619107564791630593299149559656674260376152097371954673406420782980042532438108589741411911133936174328438484577899621180211352257575355514563653681010949019229550242064432111417600852157695898446224191928099541074198771288678625677576069976876162775741390698585757909758996120602686174249274790367560219515214314662021667581482805713884757329325574163204364764219240257159360371533131013849137664140406005715661245036796516807935127744676260883832689162412529481620242773103279434663914504310057891484366455038290174538127314532911700664330106076088276860883169759684564659153333904891820730783106861156333893478789938635032287720292169782810003914768449191088945287950647165)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [421296576741565281106969248573805403029059571033337404745118543359]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 24341657059515630469505591050566880054615925379509044355161922919002350848541040930738394623629213845483291598414745461229432246216920451399473033325820177925856825790970539393263128772024650811319158755463112334482957605429558259067385510010619592910653610668750091487793480611527689710527943607026870076324584269830274827970807629065982757828022949628340775703105149783903991543196485699536953405341493083863600003739678196406418763091777371265069895510691256388334490641533823096565675161118729325319692869455873536442722544007307444989423942150610764593827724344919016264858251698457830530349024823025557663248465716626398306193976479949427438311499894473706034951635423046121815571878697762353708350399292665649102239386473156997669616715051660565580503678677007568322722724531782126338334840126905181517212588617649643009167285034808012183402569364877643956154446949726920005119086984800562992056894607093709965443308350392483681740843676200276231479018512993424262815394551508388630124515288863319996802197717109195359650185696747606894347552384999565811934982941778782846140358049724314474494470234352974840364177012848635082434504138527342266841515450815557129871631435257107892696130814124774539522291228584597636294578778817040834048069028951002799151115029906636610966896906157132565434551134357360921053606584111408311828897870874429235651659662501808027207981635093515780821147920834406332250848659412206632471528828800811656255423846081262417134368936792763624153980311253967193827040128175724794814888439639636651519895788407539578984630277759169672101788107900590872759947802365106551161508587437039909459801212665111607938584091328907790813429780812236516959177243018160863052153398231107286291323439789697446145999610212494470835339965999379931886524662066965528649965995513197085873292026626935694014103769480618148915286306690020144704501424411791786398978540016430711665430839385161182434777666768360884852288161580443715330415748857153153717704474600106800936031193698938383614346910325020037626118644413349175109458163308547554414535128880213923582058277260310720025477190255126644883182931699495850952932260389153540934293696851454668541550424759522604701389666014917551739127422105079672104268947636678218920899092099418114005842568597507462392796084255828916026858465958990683041220810790412780797021683311165931583867148562227663694164569711857194105805098778562722288288253558906837748386093852016559464442904439140511150121511430760453065122278063240415940546686803330297380924581251958299704297831461130399353991460705555746437292538705057329580875395987344858670750686211909841326410687049268709019135977030145221933953626243113570911627989547217668378207220250850559419414150324)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [1393953441662049078942749026380781559639720,15879807573285695914267187911743809133405695709,2060125674902684342549765582706,766334008842898518836296509827297461568980011913211837,11419266594095506054699000024543752081030049779,51427804778012874066381016225426676122174004070278081574399999]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1601030435076229024503533743897437121761995226550002627099094978594255152660460550299541576517833471928829666382246862753891053016266028031543942755718405702261409585990814667912719303076794135809562287195536373065892491249651290949885934878763100816637689832424858238360735339693318958256004954845130593512799742804854244826863983517674331576195476749931843041279178573536317059188348613848820832761386660330684388746547168393411854944749299473631081620286848854199362502425050229286043658998043142164215834429034330789478566002844013051777565251861576089549566528439149884967665798876148470401625655275037977471439006512086452855181349632165415558085344864218897906101445110801273072686664054754079655423141269475238178868485977460212643669416326466890881439288088497555287884592761056321537092156998508387357972575381634747125807271359565191067308451737367808669463275708313738425773530470193922777608869388423314085014906375979031128045790639484790839693491709307277361435971016415090331686144445165964890974492794538645649925668572585300115064357104309623156214037540963436058896639969408928159815424080364686145624270443607931941771085703911152746462789888140737723729055328640267879504928038474210174684562769098396178700224469321826217249352369207425387267569921444416479912528926893807499258814092197386093943102026931136192060614796798377936195834461654312773066588316014488840168658148151260160249165181730099450088369292916717860714109798773894158813806517956202771159066219212909049163582558731047709298446067883342511939735834693437488209434385654021028454139964316370561362465312327444878910481188661371960543374352446634158019711999772323866685153669036152086894697716519020872078267395218073515277374241386462539827344946210137828253460910613011783655013576536491486459419377074425369258534845853356351962718362705869488903586894754802455675143106888990357682741438709972173931275900163803434237577717364355232790168701823025965332945490017813292026892079817488128988904258484698877444978388815965524960242045975356009668559984042205573811386399447840481996054656592404920314858560379608964192203934254250598220584370059590093868967332463385011843069853645253576835576570751341851646493914469744480163349199601476307782348490614690764247207174610399332640217165054977409486388944526224892304218930515934676876269468842231371165425339498648598155968907515108803529621376852638919600440488430291739433850151837463561545215740497327627042237636966061636799384893722000041965237819805046676914345332426760973291648286944837800071817096915828857937759191554274535907315032056520880848235881430107056220032451647134789030660912763103888341770889879408853482500404543777788082778776089545380382987804431304596372195510076003334362379956375564744356754046814320233936366077974381461035996)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [295006827146997213159518213,1393953441662049078942749026380779411533965,1393953441662049078942749026380779411632514,11419266594095506054726808860259851291648750003,11419266594095506054726808860259875480904561093,9220415159244621446980557508593727933481411921647206986189,618771985540901589602582443372938483789028951242248661218181542350,11419266594095506054741319364728517152902377975,3451261556666216155977198098240606663634586182999346874657951355531775]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 53938975819747527406184887503070853382751541334158802550255675033333725502349159794142791335771907555979230576231315137467763341170382994354190652284599254380250580563592727076139315289340437346465047056577434228769321493358268047206216419414921219750401426065958956294795223683036512107384915636014228839865735620187780221676874702931783130422668016669492733474753137963750744809367738975239256398316802190943900388486686391663185494512941073086158603052172881524676967485828059212907826857360464786725762371219665532697950021969348261959540002174792889966259773717232964664850835465096373626002005493813671692183585335545167900385745897895688229696819876062390000030747845313807657705940450965703544468439182526032866035161406037622753014561383518531813584121125512031515670978132942558119499876614697668839307148227410700257500498694311254268044359559080793763726629858010880681261959515216247661274823272351721755489426391109033027421671511253830408529193698099436446686774138508566086116127900391014473820586969285027173801087919282837718019891322462044139880072804750760357324355286432102638942897972712534455968849253587090063728350964079694040509513572959741332397242436944483661446435553075351563823699809089106819187079584667805846563751163262343706773048782745013232280298183412634359621305813044808045448148364972816683372168323712116419742738830197236593301227004274122101301149111054070463650541574016290885394612826315737285689730157086423123954416706002518976979918222732334283665570266397059098371311619112848373580651913571477812674438224183245115624687443345559184626246073425892237353451124435756731263732656317981032822800253693675395494044697629169340629803004490912421473564506619567744063100272723277073698908145078878563435068265224604018358884382855783321519713101657677232314103113891917439853326600869942456472466397118025260737817955345302354846428281039950203036614287375239396577929997328949568972132870615499979339161670570099326788364728238953905788170699897495335864760997579318628050463286696125317991404551893143030656285476761380873493475737586428660177164104012148501189466189196892475738078483536728591577239383080856771988502720994825162441778225457667320703742818564825737898634717280860316629397005935893066601321108649998550553010339643083594917056566089011888378592059531112246391033847478549754750336033405270853389482696482621500203392518813535112974832260252884934776681268718929763435781220237937848132978243781687589393858039100707190316753518809753109989974561549080377326411282795474297269301801858018596802761028924738385969781412344250624528500245129290208651820440877431482544195690861466959742229717171336144261517833734444181162910331435214440505820631696400447825738943515441508233049334588501950732693449301317037805707378709114462615032562796)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [24499870344023634637478,170160332234136850456878543259372516144,957922985127706969190931752051106559917554160309662520,6277808200441024666306276394507318675977361124058412806972,34125685200089213581233402873687662354519801612187151670046813442399695693,454574999821002989960459087,421296576741481464351793284918695330792815587140781935969136603985,193449974245240891696247635,193449974245240887938151253,297427630193229467627582303,6277808200441024666306276394507329556309737655720985162598,22717259485820206041781312068154216,411048357058066173695521642,1393953441662049078942749026365390812771180,9220259507858030270402651930716473110759555923415729075058,170160332234136846766430755642867086200,1393953441662049078942749026356590155854714,6277808200441024666306276394705404798298676958221543830431,421296576741481464351793284905402726197576571433068515718270448559,421296576741481464351793284918030716785049833806622980617291068343,3451261556666216155969890590048507631010533851301545500532511844758473,8544950482765638138958159806483443343353522879817597159063133651377633781210497242442477446525951]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 256528230089403231268622434672141882736059532040034818915931789727652965395494776781818981866260324225690158420255270755687048414064359317922297463977407208085678717948315052758988245686594024154959401185500042892186894792896927725029503646111747123482476363591839262625381711114460136510736279266642481223609337703261211860158368502264597001951411761901788881020151644196875308794393853243276877168418554970605749424175024746127091321508857493353014629312984678787452655686950568945159039967408788522916004945194669450171983226373358740963376069189618642171416903079615503021417355654456743722193907147452521129148101932439484828187801835911198562121920843059124484089776705962593205884547861158245155201616743591206010918674298272389846001582858287877944840369920051433157635071016088244472711353391023648213579256963614478566565117979762160609529394034051313172448732229747732287256170640968565260856677929582817992694277695295935576259514467327200103058447754809972955453078653207799593582986894000892016081191419865524032694375502801135612155969660584736649026571818787212179588280716043429461933013589084339378770441093703914523112458202549282696033968199595098640398119106673830986164564990862469443175995183670208194322122563349114763297682254970530543164406641780220156482165083199077195372929075593235073028602311380532992995574371626465589296294179191609140862318889240503196704378956863657929963360769769362567280125183919397191078631548213032418819257435361701434991084954664408041549227913976097712884813606947142940736250617327668590542323429997669216845752619457003961667695553417384749862103081496622916225215721420328619716617602720780350794910780752322134899677840910657065554988091145623009992318029350378487455569313730248021873982106010751669327726379763794694806030039291352762783221588549448849945642450215089336520752501721564953821143428129126082145068014151309458395074411932906571625957446587417374442355983529488624489755598213722141575604999571846860514088938922302690278311772484276182844670442124171688959067431733152362828534763324899954330705917573964354615344137572843958701125322786384344464607467511453952897486941461165778105953733745417829041064957980312705748500368223727861215512144257429269533016486047725996669371748585724332140809626657753523929602306607057271813223154412414298898480796333981775032851412801589305078689682890924119187914680065323094828292204132380730918993841085801087863626390387396404847142085668852705570579744933253194706648351024197633442709651486554638694467782169861771307474452554412960685994138456923749754418768688327149090814193412812576215230336932198404140921618090236392075625576764196808165052885283437882337577199597512600020419116287537692495802959720789163180266557087699670497579529068869787454115294575255853293808930375177)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [11419266594095506054702630343867494928963499483,421296576741481464353220532610736676626497667805102292877303248352,921985393292876841411664755484731900620589990612366818,24989077512599129068293972283946467,1676988607118099727447383726876041763386855,766334008842898518836215380213062108716950202574763505,93546631938830385600123947776962680614047900825083,86178330431588794550604023478189351878929113136913504828814847]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 9017952685925605236649430078188496568896333726262024521053952511649717234813679932766823773706413006733639688445612521930539820663319508045386030864357050441745203143532453212055832431485657061137907225518059256423365643862523589085459523603868039697273295495964313822896911676935793058896749408254856477261718510390474877220629246589633331331993431264636968134389152448309228272459790171357794308558548538904066959808008935307618793950828189971130251909597185963329254533501990449144914873133898026697835149731108203855674538095935122841030451516998961508289416511427548012922306013987654148748718967175497435100804726246122625745316950214205174840554791932302162733222722562792609071354311472128683265588926779695283394756024915846839310797734835966459738901393742476501377465008988040680085327916846876211827570160006266244422387491967940729282066846393677824849315058264933722986470337799640838527309955107361264262159125396655541978284012061794640476155918315293155233726169257976236210862581211194289860824864565849899462223890601244824407553079150622845261540653479900811876293961925650877684307442336307961595318814803331101866509858007179062947637923457877583733128658820712749231474281242413783836087587778340300568244202636602314969092143100155874402634449607452323198247172664051769374532187904870106269609854057631372266226530110847411903125893413627875835105248834308042298414212548738336123194733531954274701520195234480758315493288686416288087833108389399848071750917194013730220301339782963252649719521713970898221171659929698793927577034189120572353555399678090048750756557918476125080539129220236501524145276242085203062496598523354753422263127372995765162134786591163233410133304461166300657220848776264712233634974664772248245119197546026969888725650658633029948069363565113269491126104115834595437811902217639124418313183525942595533296292285087084092470522190451313138681162798939188287824746450393736650384120756028447849270285255544375049474343859976327789089728897125276114641577548199840933703633876940283531078931383819796990112959480918067984428530551058452858973119249823194525986935040413954722677338680237474375092303643903202858046530656919065466198763246170006072550748795891194005815600426010315033148446779948731550093025315898836901144370026054307335586566029886542518857298140924912105995563344658181325235183532854515572891205640198075403964036056902678675128434524112407515714514034217478721872093665966348741239595209554184582734099940284012680247241532280468757703771341691415300659549276133070866400010097614336701520575941308241531267272470440657110475818651235509004971097742495294334565640685380660836254937772860822673118020646598174326015456184061532639221341190683538800432559768411229925935605485202764404018418577014841780942529183475340098192339502465291992)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [3109815400085126236027799664233,13738282718002213739266396344640498436321998521,1393922866497201718997359781539946479515334,17524952739485232270257452082820810,309521021180690181391152869,170160332234136850456932639239243724690,1393953441662049078942749026409373425366934,309521022045381309848254360,421298184071940371180325162470890339271953418623321739415471847329,3050435385071477762190732097460,93546631938830385600094231171391309868459682461643,307601009771293353736610125291747817412413078433316789930993944348205932771283,4597092203325925566455079292869457767748793339284308166173090110666714,20771366359741890839132004944639963,766334008842898518835971941756035839554990642358417403,15165900677800547943985481565204632281304168446,2535528496221150187045631850495]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1430097475663909193303936106746022790557384894708831424215434386800395642030197634812300314064376781749498590788766679137098448798701234368635934645516228523967259560763014115707156721679718400516138083854457154371957493028863154360570665410070633982000883990502052698712571826435808435727065530131816877011465175175017534623407475115808193658470176807399421431252333055613022179991071359863622476448800688860149493159604307355355464376755926216148708640856022661412531349459392839558423489641426917992778524888565385019523479556665055316254332454570284355648800260055335721904895541000809189754746158268341759493764539501009263580457105835773572154519284349238394215013329410173895410978177605471006226699124259617612217893159067656617673338431040290591259838478756140803412882139636785996442077911326595017353227816142169508953010449035808446831044974549220271753123472315768628097265512565843898750920620120182104872333070567398887753281483975451650625160974537321500530995524220508018069322538927183507030280671697507920300242989347231059427960698934231084177501622707564749451327372318295640876436264291649564822182296233356997396596962115158125603869651939864557025572509235997216362887963084751822720892242364969945077523445070961805252688862400124561309974808920955163859293675318974343862511806029831555942620452092603373673469062464709419746631281099544463657188606504046304593736368368325452200759516534721801156144252685664112814567830449845369888503451136375732214948552982095836748182713322185383565284347483225686642614579760295322369221505782253938500509612934504958858502658095283679710225052063668296296103406545222727550432436672904543504002425386237645593636877464723086161904806543649343439350562796516987110379787395787185704516435568740352363714328938553793070570494364674284095984648673710177688939267850848771323148374489189991239101296733044456203859675068414831824246030493070513715907406834442973413935194477652750105284323495838976320631989543478731622972317568508382186487208267031143085037838181651518202622086701760112855975174699017097425700905319088832184283741120252141123146610824246954421938534644016232059710099999901782504562611839075898920383872320516038078603780370698211643172525348644082584084142872776691854192060809884411377511426901432124186417091483195143076548321566417593202106063782363803385729477203231394804894386345592292291263202085154581627004234845842901906528628130222613148559152762960576698439983997882052659699443416034438241480086324759684463107614735573620821181978549071045919414581942391790029912676363050677526189927710394852577212375529673214297164721339422381331690762783577850528846554562115421995946638910772866685879247637079253403493433638489990700746898143560918799777915251359185683680740750670797927295559570979646252047905980395190565997154011663158773549625759575746343206891548291629368089981)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [2535567187750336015952159340662,170160332234136850456878543251856193764,51427902905629669423428333116772446662351225796966121026779554,170160332234136850456878585048599001550,170160332234136850456878552063250168273,11419266594095506054699000024345551915984026080,11419266594095506054699000024345551915983862265,68502011944739901519642438466890847163475781953511882778540543]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 2181675550390511899734732612389096324331176655908975067471915061478465731820772136016690266332225649268017684377727813462085917927405223631810219114622548281123542375695785454072492113372928246019435325159500906820391848133312862135536439632686300904838536697025174218557556660656097163178679048458087224491648664594099825469415660698175553357447516811203970805980285301321659805049921517267284310980010570613182440308380209470971737517506346792070500652085003161771977864310963441146159442566378807306511105372598540297112830654697870966361961720646096911739191141824584115498819688656193486520330694111715662319085328867118892476292885953221390217562888544382146667408939772343287495065018317525693238192990442299742195679058222563925015810864842477375291220384455475570591175958812286695263674486685773768512088888138895136828978944204852741273022146495841004688978575214042316434250013388860507123980170943917239072665063004711964662674561646680199965547770030531476152812261749891041069005316690041711778666040422945495849709855855488813851309351917642711560726385168292486567765193419589011630054685846583967600793968381538781423532649475264275548513421311479563927483777394101713266969824134355311910602888098059825371877595198510855832111828218644465729408634675460685929958775274251759080792425378786008263123442232941090312323079183067346765933766266691796173980789966044910399038289458130032354064881327781090231687083971951144150678417789262792994075170233070544433124520913421287201634220902191531656098909745658562454443575509093671455140137245871144306844966448552148784456482882921317038697565050168811950585673086609024686122371950568810957385190111535760271316203323631889071335780757747404844484979733214599129350237294230719554840021055383431023881246284395632356250233872537944978222812504960602750622565141885121663626876669478444149789087827522188383002233900800295987515020928159384571356884306152672995694955511261766254306514129022899080319477822774692642374212442433924481537303712167742194458100731752413972653252141384565333462961843035209288558478728537759192092767989786402142973656261186584472538319678854271113899452710929278458612284116043729801132824268906250386370100328036524358029519105426912246143061133618426236629163142761295576599021988119205975663502473680757927643773577488527916937195977474641610019223673053239763480971654117489934683503521848154669813964454241014168688575260766002676034217316525543593701639415190712503901108327347439531589277234579303319964349002348834681618130902033404215009464998678553605914259921804605493552914897058517816947121443711136610366649015874175384467744598287279957354752085965703588297770088383158170325129353112160710898714268763314349379594165249763656612329825637670507868268200545687706024562285991142508836566106715839406604918953729836)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [20771524930924908503036931549330118]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 199 s53 31232 (Replay.Compact.unpack 199 31232 35624083505206092209273473746683711799388564527116344200422006374497894462121128882096283483926340789809914041917227191583804616711471564591589569856847527364000303766224236203815923627342574820706770623884925844916750503583575820480143493239971282777033734434109060805929405211530013622052830803917412295483442758184136544194334722246287720259807881271254910587450680040459469392169896178080425263330936524433049887349652808466831640007490935901110567302258429557762691526843588844108567059006837213047418347307474534422050642382953169771579927439196203304625460248304225047459635597784551062561373127677097483619490957039145292356339970961497454056633068773729242663654336796942287083057460280404888144883075462132118963555290965649055632000198815732406674306239949657555302990115975557925067745353840361162600449116314827484804254738638868823677739214796843324940967034701666733007101727189503902071374577618366622135233709090754289182012713325819062200660538217913101274980904928020663325204583560795956130341937312878257357573101623452292689535369024785527842351081284)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert033455.Roots f) : Sat f 115792199666942740739680817857178112670987116320355252598368086879153093083136 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31430
  rw [show get s54 31430 = 115792199666942740739680817857178112670987116320355252598368086879153093083136 by decide +kernel] at h
  exact h
end Packed033455
open Q7.Orbit033455
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed033455.last (assign z) (Cert033455.linkRoots (h.model cut))
  have bit0 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 82 = true := by
    have eq : assign z 82 = true ↔ Seen z 17 1 := cell (x:=17) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 118 = false := by
    have eq : assign z 118 = true ↔ Seen z 53 1 := cell (x:=53) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 110 = false := by
    have eq : assign z 110 = true ↔ Seen z 45 1 := cell (x:=45) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (115792199666942740739680817857178112670987116320355252598368086879153093083136 : Nat).testBit i → i=44 ∨ i=101 ∨ i=125 ∨ i=165 ∨ i=188 ∨ i=220 ∨ i=236 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792199666942740739680817857178112670987116320355252598368086879153093083136 : Nat) < 2^k := lt_of_lt_of_le (show (115792199666942740739680817857178112670987116320355252598368086879153093083136 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792199666942740739680817857178112670987116320355252598368086879153093083136 : Nat).testBit i.val → i.val=44 ∨ i.val=101 ∨ i.val=125 ∨ i.val=165 ∨ i.val=188 ∨ i.val=220 ∨ i.val=236 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
