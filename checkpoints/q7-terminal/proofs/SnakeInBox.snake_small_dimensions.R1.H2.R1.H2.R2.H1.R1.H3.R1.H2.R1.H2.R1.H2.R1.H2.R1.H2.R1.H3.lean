import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,52349734916,28589718409222,46181904453639,81366276542472,151735020720137,81367350284298,151736094461963,151742536912908,310099059052557,327691245096974,327692318838799,433247582588944,42685992978,72572331266068,107756703354901,72572331134998,107756703223831,178125447401496,318896225947674,389266043998235,459634788175900,354081671778333,389266043867166,459634788044831,389270339096608,459639083274273,459643378241570,59379802542115,332092513292324,340888606314533,393665164447782,464033908625447,340889143185448,72576089821225,72576089690154,138547324489771,208916068667436,208915531534381,208924121731118,354085430464559,354085430333488,420056665133105,349686310080562,420056128131123,490424872308788,420056128000053,490424872177718,490433462374455,94568470122552,376077810765881,499223113076794,156149175390267,164945805283388,437658516033597,446454609055806,499231167189055,446455145926720,464047331971137,499231704059970,464048405712963,499232777801796,34094682181,68458745928,68458614857,248518890786891,248518888951884,565213677391949,530028230643790,565213677260879,530027156901968,565213676474449,565213675425874,31947657299,33021399124,31409672277,31408623702,33021464663,31947067480,31946543193,31945494618,33020809307,33020285020,33019236445,26577834078,26576785503,22281818208,3664450022650534889795930886241,66311589986,67385331811,65774129252,65773604965,65772556390,67385397351,66310475880,66309427305,67384741994,67384217707,67383169132,60941766765,60940718190,56645750895,302267762492004626020765808,274910391472241,266113224183922,266113223659635,266113222611060,274909317206133,274909316681846,274909315633271,257312835670136,257312834621561,257308539654266,556419732115579,547622564827260,547622564302973,547622563254398,556418657325183,556418656276608,538822176313473,266113761120386,266113760596099,266113759547524,279307900129413,279307899080838,261711419117703,261707123101832,560817778692233,547623101763722,547623101239435,547623100190860,560817239724173,543220759761038,543220758712463,543216463745168,279309511921809,274910928015506,274910927491219,274910926442644,279308974002325,270508586012822,270508584964247,270504289996952,560818852565145,556420268658842,556420268134555,556420267085980,560818314645661,552017926656158,552017925607583,552013630640288,283708095303841,279301456892066,565217435947171,565217435816100,565217435029669,565217433981094,560817239986343,560810797535400,2436534410725430145571917435049,297428516916237805762154668,3723878398533872686337485443246,4864100920265314484,3723878398533530390769667051702,2466273990020038690388198068407,2466273990019768437023133438136,2466273990019768175309298045117,3169281252668908119269103407295,137394981971901297703154017400068327541227433693383,20852545625784340100362611724095696,2436538037502888989452999004369,2436538037502888989459441750226,1399395301482718075627087114560237951291611,37931045989389130797277,3169281252668872081673844396255,3377255188124370147898277368034,2783043968677019747992880287973,105504411878,168167626223812742975709794879411130607,111413072112,272040779628483008852365555,112486027508,16771320209857839734389794407963275239895077118,113021456639,4169522296563682141103287046400,1911609144309572040648746340609,13738309958539715210127615362376477275148914956,3525801946881099906468215394573,101210296590,3060334074553449714211733901583,309521760131528172886528272,309521760131528168855769362,4576185047929950487,33208048925561006493979,2466248599036051936418873250077,2535534550739270582694312939807,110874038560,83493556513,642530209001119204771914347996288599593251,2535534550886808491091391189285,2535534550886916610473971421478,116241764647,4288330689821401220373610631464,309521760131528172617109802,2505891698054791865644159373611,658865096222756303902982649870322852565292,38075268793209763008814,3495149591802810672,319162319768746440194658609,319167042423459685991584050,319167042423477280056840499,24795162540335207420212,29517817253581004345653,323998613415072910710804790,324003336069812545592398135,30107896891158669955384,30108185121534821667129,593744332591421,42417525057,336089347386791491111817538,336094069753274360757031235,26861305980577678692676,31583672463447323906373,31584104809011551473990,31584104822205691007303,340925640961069163683057992,340930363327552033328271689,32173968282603196322122,32174472690159508328779,43388579617984232886605,43388579648770558464335,4143681137921823057,4143711924247400787,43978082803605688095061,43978947494734143230295,4215778315452092761,367529978328339607594733914,35421207775309452284251,35420937548335619248476,35421207775308377755997,120960507810142,129756600832351,116561923903840,129757137703265,120959970414946,120959969890659,129756063437156,129756062912869,402469848453478,398071264547176,398071264022889,411266478346602,402469311058283,402469310533996,411265404080493,411265403556206,384457006108538435426783599,384457006108538434353041776,384457006090513040727282033,37487243142355005411698,37487243142353931669875,37487225116960305910132,48110946171231213261174,48110946202017538838904,3855521139105272186,4143751515256983932,4143782301582561662,48701314078767449182592,4215817906461675906,4215848692787253636,406215605132538870822867333,406215605402765844655116678,35421784306439090868615,35421514079465256784264,191337842971017,200133935993226,200134472864139,200133398598028,200133397025165,472847183614350,481643276636559,468448599708048,468448598135185,481643813507474,472846646219155,472846644646292,481642739241365,481642737668502,423142632912737698654917015,423142632894712303955415448,37487819673484642947481,37487819673483569205658,37487801648089943445915,226526510551452,235322603573661,222127926120862,222127925072287,235322064605600,508035313275299,508035312226724,516831406297509,516831405248934,230925093015975,230925091967400,226525972763049,226525971714474,226518455521707,512434434576812,543221297156525,512434433659310,512434432610735,508035313406384,508035312357809,508027796165042,239722259911091,521231601340852,521231600554421,521231599505846,516831406559671,516831405511096,516824963060153,54014336708352823988667,4576185049811194301,2416724952245224838518158954943,4630256802035929537,37931063654105624646083,2228558066273847025726026191301,393640733708743,111947715016,494823455625674,115169989067,3733767406867821438183016108493,305895130336728668459373007,101211345360,111948763601,696978715322273208261364538733333513376210,13738277273484343004250980930646779528030589400,72754696666,87048562510824029707964892,87049890856572108216078813,4576185048468918751,261159709220025824889737696,2297859734160186512993977930209,110875218402,79794122149425116526809574,7383559757467862354522916427796967,4053716875230843369,111409926634,59622146906760527679979,2535607087174017300965702504940,272035318491314928902377970,3296971418331779571,1263271718942948137623049582636659284677111,3525939781690832535776472994297,112486945274,102285611515,4053730105611522556,2535573241236087292604160414207]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 184829905740835341049409925641169231440937176749743016888907028146523745996904154120706237140184404565068872926814090245367944976348592296559683728217640111915593035476061354168311437665828459951981853816695818983419000619088328260812551905303841093348642266313116412443590474272751293974372050003003148520171133305864220488356166690708643764471446838305388813553227720797238035269988522845093986302266769560549602919997608249081534772141109744676637985613654323378632967285605501243374459478040682654280334875323671357774472092579664759739679355178707994881482906764993764695319889790755792730033123142207798066441572492835529937250256855484121914612380331493810564252523289308545612215057929732133759578608900712776282357263946359897596035011885273682375507734836292146658773525465085087513009904021179751717744499053746755515199141235251071734688200815780533583731309850270749524580486542382753373324836944438070387427175852422038593059951010956407220991092100493991096836819975108773946585925009910080734665919329244059697503931861301882515412323065761783265735612954850552061284631636704231913026592977538045277883697622329956838865966190010551766715051699241808095931482118481607737121879468242549474632656150682594616206608646648695041969818828055528988780838050519261327316556564605054289412073852829678233434648177256982094256825186678916149931069278864582917303117280289609145205024303051064667583327433031150355443630871463984187260244233454204733815714636251451706264598592398852459995995950296760009068427831202722148599192737400783694519591109302927345637963604042339024078026125556301119261029527445893325653964096716444018292577047080639657590380042140481649176146595111858505839348456137633635735760987303552508577839654859250341090921098883501689989756592790245989265045198216006535123895241115337505650207963228872162419388498219353134463984329278170877480792759358722926488105093278262009547781591380129836416992560382862435745932524691997845529454605661891429472021860927533421864903383721245871429708136560297805818814298270327024536004315254473784611342877594160819386262325165072097445883843791797840936802098021839264592513280171755968280968180384723592972676700929314191950775681999291465218193038527385899294526368224561211476655788076838498681424153288246104622835034195629790767437703425383592242759509447923648082131150403865634431610772597476167362545881986595579078757296824242271673940740319781640885355066010910730827007078761544515264662255754487257901957172300959478911599084979706019375141232668093035330876229760780040249217747610013226491273980456238991637507287000329908091540552827201705327122337515423878993615215885759195375065457671735123148108131778361348413728550141524445381170720628894259795506862081618940601796715287654171624541617006826893076851030975014382305801946109322178325060684438433914640561358970779307702858658332192148966013324398695980540204110747972597227892811532208220122411225808251989921554540322314697155644268550209485145705031935672461992452684368373679319917206386203212647507662790160228852039429587230010198675635800641253173215608044032646338764480431763075914871581825876780729353551841714417383574891047743012254253974141732366211509939917862334508065918832640318006159848898438647149068470162276861041425225149251231072138298085373851709626022361047768921285798917943299696003993022973416027572471664727303726374798615867936811750684756296526190982620142530275815073132308695436286554282944530772497766349194370844499534844466035277755566512573573736791901002167511953008944945842898504822604949922378503166389797983265975266176411089737747590543521842395331117586875234221733912291991914091647629605527392120407212626220654668534457521647572868185330536942063212387208507910974741563221203927513261176174866080725543167538667096364838658638283269453612442846897279436703850696177897037231853211229107439687560710946688430635027111209358379380975514530908562617619595308266012352837300311673128406210735951023504957553805700392570609140770803512471378038255848598366436116927073720473871432594980176287498296742995706714385479646171075110991123184798205963023850978685857846446946729805257500680321332796115207346618565712846782466)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309521759789261203912299010,24664648149867536805803188774507011,301058836456195225305223684,301058836456215016514523653,102285087238,696981374102783336587683127520878750470663,2535534551182064515650640187913,494832045822475,309518217924313865796751885,259947093583189105867461135,2228535090779325313723062817296,2436538037502888996056511517201,2228549598922160290212132721173,102286266903,696981374102832885625458049498727904449049,91545702938,3377206820907361338047317938715,31437053366340579103260,57555030535047049515549,301050571432061097470530079,85639795233,110875087394,92084539939,3377243094290768918002879107620,2436538037502888996050068771367,297423793883118828311482920,3050424501049698376993331089961,18256347681333354156123599628341804,2466273990020200852962547634734,111410909743,3773396000105323967916474634800,696981374102832885625458265680306111255089,3044780834851951154,56964734724688343863859,1361279023846238424187659966608034996687413,2060141394480546736185683612215,3525793482629348993020049101368,1938453072505084509250413354159590314480185,272038565190435066119492156,3763601284147950011257085366845,2069153403604909313644324564816467725259326,33207976749237968671299,18743184895460570987623516975764036,2505885650621626425152468881990,25151356602514042871755059865260617,154207973503776638429307460639284564554,295010370147117771402613324,261159709220025824889836109,2505862676308110847569822749264,4053699314454565457,36159041524856930374233,111411499612,631633200001292682669240756984256817009247,556420262859446,114632069815,91546620600,2535528505667450616566849016510,3477168185890771647,2535534550886862565076735365826,1017766367496549188138677246337737657942601245129577162,85080409565397538043753073525094224617,142237781341169274467327020842718204650,85080409446555293977154618759897027311,261159709057889641234731761,305893210505978000819000058,27585225979347966233626728443548438,4053730104536011543,272040188684022335027122975,3050424501787622185336264332140,2535573241236033247208534971251,116242682740,1682524188628024314790455853398244268315515,101211870077,3733767409229292945178363040638,1377620553069440609303068368381627100697532,3369037809536471997,3733767403473152097080580903871,297428516826132819005346752,24989077562165530448401333295387586,2179001772729533281170834887619,1366728194745125389013593565383410324378581,113559376854,3377240670830688905012785583063,631622565933907760608991022519300987163608,11285543801969603924892672334242101691536937957,15879497304895358321493074024052062918437639149,699423003795010623981310684806232489958584238638125841761767822335]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 670250903742609845066402615577471182115424267492781776780300028246200436834581375476706314231176308638840913274102392421814926132014155017478221901701270337737973598714278414905807591079476843577753189038150618029908862583761796243915865050633282731546981153002666843837471191358877180195269579064209075234819099010531572960835001847919667664874930958389093177198649344161223403432320095870292386318404855347595930719569078936498143151380124357420383088606279388568650897090899895733793620348771059587947049901824052741299973300377627713755356392112720709275731358199075006320947669459176124281874864925486472311585640321098473963877384120232991049367962605069475620598604134623734328102492673833796387729518508331961988927259914555966664903458338711301487818114597407194727626545809510484764971922321018350201195243311243594752577547922134828102898899748267070513875309024595448554953844537693185234414958526681441045630255574953706290272226365478126658317706064202559900613812972927747659808466398514399308395056927149506914815085546828618600075885074971830849621765415469965447110117310162362873894801091764720597007804872541239824174614664479535728128427842767607262902883842509359477204809227820479161589851891103173388530382302476392210335457753997367049560946231665233109521919204495533701447029795928768802878716458575482541114407268523762136541554311855390622435007747776931038012816621316355355220168692448714546281509658641193791099868503544246746734871559690667272984692974031944454495465327352347918972274308411914503686346258600845925475785667590565779163186282075897723907440723506614086566575985049248698945669784507783369207182149878249511244927277541076119031755832977245642201199419261804162486060002874069424397967484435143158561295397009671681835879201914728105036875972239840999880020935774998102177893196587320868727837965112655750345372447565675146573814979347037008453305096426895072242159398539219343885655620074031629097217653604527778800123806384680696635972436323235542322038838900939871216095952786910474891501522891156079411114623169922285860199441386548762643372940585155800386030418956031878927071408260226990831829975626349736130284431734480699534276646333488579154350137898421339738818744255418388825491329636035447245424535215129382129978537202521047959734348460088722981667694383068520808437207297991272181413977284220017693848276412051364268853962207852580329077892873458939560177685658212349362281919225700982339607271944883797992649600273935661493137592194326387958558053194673413309010944762852829922410382521394765450461448310318402358460934889216717658298174913678953671113789690866167634367352981317431719912776572333987133849443788596995255620037748735353392445095671307194096099354107997453035346754316203006218377403580586665734940940297021880364435126531720751088859904088565217750754332653795389213203641659481812933326100562341827577413525157988970523478781770613574083521636797072846045874293759453120305008388986263865267264441138490244145282991410413720166437977851634638255618659173356837986232219028042590196516)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [236622786837479774653423997507014366214,112912197683064666080777961992069773600142788793451,757360024172704262662206076425354461161421021649966242,2535534550886844546280179373219,297428959638095574791591079,95842636968,2416686261748444168400445510931,305891439979015238424237381,11285543801973823646637887901373454085123872072,37488234042038052164937,4161763684406007115,2436546502197433642309350856012,305885241656811698594649427,205376111140952778430257856206034572635,81881699677,3188929012572296542,3060328025496574568637892531551,11285532912938082176607057073386016268541105506,4558058484734498147,2476107384224474260748643505513,696978715159934722614811496354023416272240,494823455757682,85080409565397537748298897181458961780,20284638161718386992835151904281974,309518217924318261964445047,226643191116515259533446286412783293823,658863766345723427390424540610188234331524,1904774467368231530138886741367205893590252342188853405424266730022170491169314198,15361064001954889835075828741603311030884456473161086407309713431798507915182919685631]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 204436503368943639349518378423091743500288713535875878771468393784603118492462477378668472835627372945876721083952107973796140701822035522932091255315396054945127489598733376714016116481020029203649631667009226256734272056453910797147444799019650039761600665262110318245046865148020624096446480388237059037884925473454735726440702530760364597562786665879677910075804478261410924099253831140652332224370589387355875314400207454350095747852232164123879311195298667407370470274325413245528508747543416657850645839349033295849057983171756553986021842308255598167596518507719514201590894203185512863249883804568345978335340438056127663339458807911886084950869028429503484029740673463220847684697002602643051122786116663912747757719357267559328656928399739284877966864137392603995758245160808898459103246075667353326254868360344605074598391524902575154633916065369395878371953557504088306239825141401251173778109299702186786445789215529798380057139739063010643960050217630205789931243128424480458930499536580736285231600324490414878413254446335978856868394513900603260250952258022247006974348786021838583213528862155933263907361763981245172572464142183175115023448997831424766651034301093668443570309850801484419677645538607349476445175795497204689243729233034190417351460411000160795166292975456270273179936557794573047656071785598368281480290901262917106212475767206903039041759402447296751729619649911819979236645912542338802100323054842550107541994611100695752360664858747807454403291126726099509791627607799760696586343377310357363662150400417602139847641480635757511745581242487400331753185025565829292286309185284569341828432215985775727465236216510046839960524411431695841800313702052454624296088868545665201060095418906424797960139938125962779028908686944268307387639123903097114690138724666506689720551121522247499763538469972563286063426655551161778309059614545228632270724038570315278521163575953352522620266912498165298074024965036295008019497931783938839629689900031877071170222000852409773692324156666329443256973829220156909613384448203327283387917704210815288067602831179409695909616131045457451720831380013823408671159906492471644006885713779946915976938010063994381985736376403145832093445954106027116386629931384901360655860998583012394659431614817593197409850674597581754173340236884783567378646599369303507257317665543825693377259060435570000894428755023266098057947443759662528666900753875376987387250915400725328035902025893880626699198745400024209498810234656316905077940369035182017544576975210344822859586007935006240312204676899363509702212505906675965027642888320210916472849237177687547083941913258620984268229457549649453776224775858874250465451675249474738425236501698996990259079148079329259680407250455741300797946673135370803718671912740537922384060033191974011156659199949603504825741568901524714547798234678622518753560510806409434763756)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11285467570747859367078162357665550041743234634,111411238475,86177912396,28042438110221288937038,73449066387218161905484896368583168889456639481435,2139393735511185351965554251357,9817646994826985257848702226798176,2139403409131531649038405375591,302264220284781517201020520,4053730089503626857,111412287082,601691462216402100540565225329153320901822649274603127,110874171103,3945498561837078262,85080409288097760022554100975417300762,144237546115328502820895684005821290274,305895130336717664750147363,559777421822544435681559371589468690500162078632449845,3733767402144878424183733360438,15416453750845174048259306918647610,309513052259448690256647995,3367464096582479085387159050064,3367337155239384912206964070225,27586226367891141321414389369804631,309517775202462680950511516,4053699314451879837,17525992734859062564842389647300517,2347314450925961935445609846749,3050424500459384547833505519582,4229023215817616304842096646113,144237546432320941981885463717309192171,3367460469805146348886271072237,1377620553799676697814009997968169830619120,4017560535131854836,41525489723387704187843062934304684188932022301043637649272486892147087354,618754914129336018955949178511302426613698712349239136608824596479]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 151334145706670300081003207366611327504879074166688296896091138822323436431344049557799810272868174570132492017107268343064399997359759488819322964161645687483669814843530991309511964250630435326359865226928051124692550496681920352569393446621876695738873013971080146036957364833309861975809852352297230807933481618411228639374547411985014907889548569170191260065120688955653890455537834203785003014119759850225695081672753480556355600952956888723908901567840747513011403102418582021015547540405774989835483299655071866891700679291502600363447642974350489426489038721619157768481737313226737760707978649363033740130648402248758116028030844765560000140445185244161347139990860371811373663054306255523054703086727008981521832033655657906215076664375201965966171465595064855340340962770236475013186136443421470714399940524655455480005581170684289814358013232612666114360612216018078249623418197919487728332301097825787929936258286644454351972297299771441236313894765375241390073497866654126823726341112063910409323007901130074031681283935673812636997630265734399075788897665224477121284713370952783309843260662246200723002729801203730258161084999712348364924237442066120891166660137564813782522485994429825091376327574529326476802032164034480898610665340804830029161511216601841839640668776831258259411265778871798948122010438690335418616026202478268057106956500318201508738811506921316329084426796394920690077020300315204189063994320047905411471388374979097288834471587547485648272651717033517927056049687067100786228479153321449166513435066996425340684454067588248653247024229509310676719987940657385667215710093572074422828489495409274555472615279716296138758359175886001443548566602534042503982648834568616160477310556536041147606275780883090406122639963718800038013414330283056980337318887555531363836665275477884120353791551391803797576934086897900504594481953996545673946124788086510255833823504620655824821716919327249033439531548083854574401285599620860333367888125775651550847917531238765918372077740774203653349351517654103330651826019500154044336643763949860629236750232844486085812305759741411150611229161787330688356679137250401209504492036761477288809094066999791328953030474416635852969481768120986842134811607530110165340698883864329911576285073508213949645637209037892174793836641641801603655464837359006363840024238669035144497730566273248735840339280603167282937742631788069730738991426996101249022815439677726822577676325450172521474257753564895297435166820244827243348534124058811498777672082151004068639727087182095117711222405998485695495199979915669619786318909055366147254953890878871402835259925592609474842899492253334132315719193516042001440123361387352756238891909075933734624890384383841018136825826840056965260303270341156086243295993088042725537420428175935357856616620416874162909469992798340741436378029206402742375816)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [124239058379833143089262862246428638305483884206193,372358007887384040822151343,302259202175828143478118577,3116836226643400899,15254085524411730148436741188131014,2505856628727101341877794117930,309512757039468324679850288,116242749868,5811824775118114143070415433375751199819753374168589179326,4928981627034994567849656110448980675015790175742021081594,27748564899480122982871284213553662,2535607091896960308367110183423]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 65541866597926575759332890605526913527966283507893525269558156622743779547603348723422495341787866112393798677132430886700036340834156890815849169512381626869337160677962910174856988577514202001552246243806309607353224910753953830395398147057566537182189674624488542309050800446799237907881362316878162583025745252338772607002302002579148849922846616918971122660122246557130346331433112339339689234242910651811753807222932335669888722868246176938341388024639126678547270528000655211180446740475917141814119652228306141153327362529476694422005498697518860474065265014907063825919960786495912668959248823064034416521191592782842099463404893464048531270822456386406567031250121273180879129455830849401954228952879885970164225787980859078410632663641090048178553151526739457348293463718248864927287068464415574188820536263694350672645880898061008374409379752824447699269950879118550724814787128647582598630025022258578885263903134800154865598796465340369096232806293709332742662968191295094684345826273534382632802770025508532882597520590323896126442196229749875963190384801745838580674801071972443239339114773874387373960903684688515360386495857126096243159305802156059771658169245707476836532541533337809737263463814771663782574451063735401731512986423411818839065664282329042256360252407339799016064786751856236308028493136126621765342565602618675846339770049002720272462720823488549847161763186579621496681542255818531617769718146360606226465945476622546716174401309053916103175594411546111425815238058280191380499259723695303009362219443771576953003514963469470248393750816573055126212707978124510883982613372870406143463637040824229577722279527815527961594224537294563589583776850978215497186806866745976461887815517649402456465564796621779038841142979861460127190164781464130876173177492203143294602638722913646315796099789009429245528211955330363539951797115314028371946781456415003069114136426774072576315192180103922847842254670085989694259267154620158768117195204803649724600189939622010233122176125978257789172280036875147955936506810960913998306871648596485016667362301788910555440770487267814000387741838397418623503779752670309288708018692853439220261609348114286955527240515552869373282167716594799456514118131210161993978905038375415653998092577502678729886134737406937316640176460690773421087791493472058139327816700080695194926409525524862535011226176727494468931152774308574318443124081737385664985333282070505716973703619398753531296394874322651633611814874251729480308474822650695619824759497306195616689570544937284746068082131580319259091206440860953653331120440906748159052587196705598731239850280789701922064334197257715803776762931826900260252335933927593585189670480292502285826575005662706049544458785141387765699830575894676804281711004569540927948912)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [297428959602000800630118913,1125551385754123657094606488380885407597321533097548296,48111000214426741709323,64474616915991932552030775886037522965,25963980097068735287746914843367960,3060342538067312797528396536347,1267796893092868020350610971165,92083558943,18256367485955687388169717814434344,702421235050549459210682821827943744543278,30831451533064366591316355276741168,101211413041,64474616915991932552066811280126253618,1731562723456584697078994972912877554047675,305890997743625403919833791,86602937804432424054589076708399383979267033570003,143573987109859426045422714321969093333,3763492480381030438517520341719,30830500659705648536647471449643736,205375543203773317159314457314769279724,2060180081139792081243101993709,27499590795084429270270848084980117630224323046592962257557815729641364226,5811824775117846512317390466578019341975541792709305080661,32142610971985677075200741785530478077488288376267789298178927,409769406640923958519592048431964635054855004243118536426502364025,106579598202,87787281275,123321060204446070283443069,126947837663289957807561598,43391814820897157786889970144216970662462624037851057447508883,2828579462211574676,15659882298307534504259040665017240,7552904343683194910321354850561426677864555289470143437725,82219102154382371886703177114598433774484549409694,86604008343651116138454625606753083150594284067745,93546141338791507776546413824187510127586949372877,24849198853471269817957793268905948091735651571349415497794591296148085719,2466248598445702049876606229465,14389381198047369661012248983525269491566806377398686291100428231369129954554375609332,408128522030479995612799148287296999304541517101874180348122242040,50020434253465493253450607365817940068573624084409143333100543]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1176875784839153400657688242321124389148622231641055233353533519805120573171802847191077952741124752488133014721583109312977216016332830521981793757732230950506981525078896024943298250776665176725294235179564638079773228942207745990123701412203927866541638114478445964016257145523134778665029399039684472605274734154013220769885561941858209681239167393660903464301225200893414772123083060749668613572935717963901053347447979136609574199907166092957209724220585583964359937966221106896456074948114331581730412749311364473771115193924695781428810636302314658158274686816634175430824128894986604108399256215932746577628285545493896818701255758786129948979301475686786962559966614799922371085322221184012432513278267567788507511675824749839454836241111451909306843213599909392957674055732723266047720178217926792701533395389339517506267771184754391567752874435479556374701516118552537991959775383255024484624562791397281758031892169733699860544189540047295525042280974870366263179744773618046681663704459180734696639169718459539965634284055845505738500078988536100863062210983147419731468010235829221100092731315100940663682046504200487512998452153627585068794797046049539242527070303087417424212899889534693129391047397791405929587731707086151232529036721729231706906745393739419223347018122351673322679180005219134902533301416815375062922477020505112655898816489717512851991487550283424145674092758004137911928597410207349609286112617510175279010378105329727460072807521865285652078405482727407683172969959934893836253738589879792069277726933725824796889397468861028159053830029807187961298332067329722654868283566008531031387254199704102366323904035503533562314058708926372584283329051693289955913982959912418168458893199844669510870066852285218885934577896107553896744095894242209020291412127463724596578532696812508518393669717985432029421394750147465720360628728346125951271783759252323642461507749474014941797167677772157982375506299020968677183372883453077047240467913325383919441453662517380190189263387083611258104657349001423484251144929736513002208545560247143839968129449583767889104052713218469064774941437439918450427477269708398690049803317153029813290426513147234119409146307667899124819613594785814131695272735492501300370973937845816601179452078784066389498399912796903592917886515618230151044670273605585280203431694964666403752604858406212709694351925208910068603476379843695505224880565610354055998051107151192950255397533841697050285430502268907334286321245207682819171626758846498775987724134660468106177139306831940143031013090867575130680854934088732361287304410139057604333948481097626854681498174717038876645558758780559763211868977934941869251840999769486488053118970698881114003257499675377699089113669965259486358044025039970668366010867857442654117970375393443110683027307349317718606957822987489226328863107813508571442556857883682418737303936984891440770704798817233348649471512303306852590824936194045)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [77586734226,116061749163933394472017044,195422122309592284486144733910199034828337246706067560354951621190599722933419,11348734949232499658237291556000985100211018356569590650270217250939231398346542715210613815516359,86602937804428436045607782402306885144560462372121,2060125676673734061543484955938,2069142770024421090913625308029947656936740,252580904514252299758393895815964400936,1938474340153017067907922040321053486095658,102284041515,37929965000122960911660,3260942620772146477,696981374102832885625458337764297018187054,696978715159736629234064565714914112052528,696978715159825760916893113094706848996657,305894982708713084797328691,1911609144309572012054997769525,27499873874521421931678894793675187310279285760037746252343411384053800279,3525939764424409860201566575976,709435189485228917105170221791980469404298805456280950,2139420335421424096917827362168,28884498556211608336176421220261242,3070322219674024808780246228347,390027771474043926233979337804628565362708256403659595623356997000,90620104781618589122656959380059474342369022320019,2828597056546413972,5122975734682000989982456954650996392955274989797182176624032195681690,62383530058388248800822144479985995688771599940822880488890884462053018480917101774350746949810688500793035890175]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 86167733547921311492079231442147539689250739893886173284465261364344295936522721548415586720680696522610163170088715581912249296839815233689926095952391044113222621713190388781937109261034678539433515827156526580404293506005597096842818144955951015628720232764632399183986142120070042856228875672517203847834107741316071436756201124741040913406964153254572328176438897531937885290672750444579116526101988208368342235375889542605003484556144560698935103316243976063609269402696943061638066547740899234810392409307478913031477318889793890590729910246767008270865909875834164276708576384419463662934723369505362659918366994251742939350267216672427256567122349812858572524890339688659944421023727046530315281608993169562531004649515623848562977133870699538817149805468722510595136135195001771016821843535036669020165105520700055477252181677003741445861210777145912758140362561881411847039598473047325342226749800716977982070299043932407381420161150609461078894458617854257040984898725554363897130659491406948850390097655395055064795228450632926485278674309780687467970690196307197581060407177616426953053924413958371358934495839072143636929390277240754361307582276597084753128431090591397317842740338309915485290384659102696947931646616930056465480793317761787831255182873022311480538876541074063832475011390252507523506365829288620491709922097548642207392494266844950789014179907064037700621375809559831254509978077070876486003184460580292729443088019902798985516344576894197361492675951014082168812321512621880643628766073510968258343812687154560408245695720789571301035767093536295139479649530594367011897952803404098978620216415290998300787716638004768050217325744607752732273908258308749944457937683604712937482960549624231048081734454787780538622024310761059688201493717273816021836552694923624155694415678270556786015197946052766287591188638764215135783479682672291963643419418125309534424106855625831882041863596022808226024034870275037271992516491242016352533849888236884496741086468145818738174204789830727384880625817747627853806240792516286939336381357818570603366430541781819027673530829478801550260260739032372769061380621698517486383167960113094380694031321546242444842788502324671060554251477321590017462538448565838828369922783036727036503595787498993515983878847808146265572713187473474306667697332072393220731494672077599397636667613607448626520764624822327051277876599337386890386385753609278747945564657629661531378564530765451940244437481065066289426333515081447782725995865235579942471242344296581636628230344894985659841760756029278305283431151637973720125816193270384552411215589683975785116791925948758442261386333676992354303330107563052799176528230294174111245429007394998588430361325060249671772555647815522797186712027384438224036376294117048080754027767934412327708687201184731935875628121073410868648352)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2179039251644037018878027898444,85080409377227022490488878101558861404,27586305620232762796309869310385886,4539771377277378271,409775835177861431869816998475487236917969893162189916229922856684,1017763808619689666817993681588370426382058939235311350,61872926600581971932966408151494727571684156855610736391102202,68501546033150306819577001782402023307088244204964756836720381,3367308141019678094922330283782,124237675684624855792586653346815545961367978254090,848831030238987,2139420333945648542224044269325,85080734083956032764054125557593022224,10571647681204643071973601675272863938943033209,301046291355035431272226690,16308572740095227124945018983587740,94768897949,6106198629956655462851696208289260303982540490078993817524,3050424506805154581182138687413,124604121693063309780678353421684562928381725384642,128285431259250336410059529085682851780,2069121502376488532259658396724028643090374,6106198629955897389970753496630799454908624420286822490065,696981373615926292446557195837770306822099,547623095967700,90988513424448469603773232129599550634977696030710,90988022737243467814051901341858762843447219855354,2756530640375390204,409780053414696654174154745694106096372881843009852386461946093567]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 17390852166731225707751341356293827089890484082018773850502569837799755773888399026558169016245088189192114294002402019824942738639173952652654679291248897618258337184076044479254950446248349795473252440156826377002917668164973497128047981646883769625378496739302187064742610965320884482041402838366443454910147925218035993969549717392024894657204460290661460483977379298048102943563590979597113185112019096131253994209602007531938718926034108293081854293754275819681330824341480014658551783661759000546603623982337751493943444490335652107339704735206657920465555801304055096521834369460573737893500358408343007704764813891697656123239137896894351611718303218658565626041355012140842864109236367686106948746228319572974362670438519575699792402960435971589484288780302826151319706500571205037041628757647648767110320292785134649500904369702518879822487072658310661143617574183821278905716700385820795059635166492696259276486394250702113933785038919987376441397857815790643387934415006831609711150907933329201960024971770196444739593231244021317674026629126862236194027814959304608693570200989496394223342992545509093200535257228475246224420238970576095181710315819081158155866863094365943337563659118568870264259277710764551825135466545392171106098532164913035045588105494968304133282496366327804835062599759194540148081983908364238647784480499690474301749561321999989755018860487081175840701598803687094099211176605188276954074058038134902848927427082080133376138474778774090722525141438269265226146480799686644551288228775149311559027028577015710669458695217225148581916432128861369227296655669274754802314910659431540912956773082597630995185674722833713831444953289701900724139000228055273822908930983080888154944544206696947029910437589776812284399416481625468114918688333609901526764464133968816518480711099323460302753465100075264611559885996963761033474926104623219951788938583352814069163261176118500784420630798062182418123432245896611603367994997964162479719453534437722810288760019364058823943680328675558120643510755788348423419287479145837821211734111266008935073350598756294680604910082417015364030829394398442682642734141760461987257270270817804127705631060263575881934109384253050109280123282657877689077867157528670353553817981048214982274361723531645315888044945785364430211227721147409523409951004397118208383808189863468903033798839638551493730487149645970570781310317956490957165211463225273159047660264072077391089957054682320130117073026529345491026846225450884540818284020467845293754057009863866665535284867716499190476424751709393727205946620582625442998681143528842565944457695040439210679613487418206696071511362219421677067786258465055594167378457800722768700624529133655603709723738773081638312222110226399634352267708691124187347438371075368587304284386669402027061797766628655620435741277)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [78433863720403438731598630887294115874,3724005336778040008708385939492,424454711451715,2466273988249313421886431699012,1290484336084551156246777332043110437527765,2828597056546414806,354084893532376,26174455410923356073520350723484669949130558220196495868092676196937638173,18255842523206668091887490916819234,130083681978014916361472442862212772382078712029475,1911609144309572031850237337893,301050128710203330052006236,11106636888903509306117155723375535875317965154,3405119383647625571,110338154918,25152099518877025883517150947385770,70525840083318986578441534602953101492107021525446,10571718459936962627174002057191209746731016673,122967302034352671436524278845081788909,15879486429818457948312533248408059456838050287,27585315118283906760632952316109297,10385792149421420763507960182350323,353822251716549821234482840032600336285057360242399956498345763327]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 167267920821092847987910369536014573583898414296197549991537052688952018291836781918270327677123059477671388810980272372252657475968502950042576149495744856474008825711778898797053636637668924402495245151875083504490970392905193597381087552479020627850911630569667721360346667529303453233273686809133384713233409962650521778627961726485247185421642706554032576211927419079538910436416200540140062949981765526810394700674548999294035639625671309792555486298768523898253840626752756572577968796404348460947899036917367235930849276341935702897556440576081531220762297615910461309908423972553784157835403755259658983263472738246651046758075551538031135895978868588810347952235501477158099721705069400117678988896458264721819968537855540891258254431665955397650646440232550945818836113227596788818562492067947265864112041031163365218465362240679975458139645066071961413064869676832246067870133896013791598086505436712152855876701033268050973813203762149473216784731230725531543052080043045426616876152833736499849721451765502389450805053895562853896688333912951643674499465567344458321046130465850978910693166120623653703364087680932324392290095104280232092196851967469946498190782276543380407836792749762347730871571440072866299167205177226164873661796645398595892737083500210490220310817204988959384241682733277407455358874916946817435583365391956522402934235810608033421251065958434847222132831167047455196556708475429453179304486400126215256050553403312660059527953161381196227230318370871951884769050740830111969252481170140785355038369866146919037376085974016496333507941137817051130878087135480931800701195076661581854551268124689406797899985975277332227866672599150176198094941776896423852222864293812819522449611930546788097302611448362496046768888992539011021390105211803843542531138620259044154001100683376756878274266141146545378601423518937162405439241456117934249986699439671013377335707287833123286034018086065077796242851035030110682070562665169125322711647384715378703434121902016378978908471817378889138426635328866804771572624815855836937820519804122953248116940615150408389825815398630050637652354557830923637749258715349176093133741176863560351098143774562917471131341592875060549863184565184976740064168277312909716252315973617433972574839398225342188406145128953889756345849807020881171679335486285714053426453765164523271942720932983683775655111593584457187787101106577024495102455236735723403448697148817016877769082866008985138714671636992668042878483711232513489935144682657193609170713396336759600093686034351011963721516138349932172757685154080125530433639194624533097054814731397873002084090643672868773983505088014872992115254822057953662512508525144620962750489152228252357893380546511027652899502203032322623733546110473247893901928304687844986723993980337705430623335813167194580963586386614489414537435588045164453456614818281245852953820582805264)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2535534550886862565075661627913,28883389355890008649965688071528993,8729860939531985997287461085665900631033691321552390464041,114096775726,95841591855,3260942620772147760,1290459744474163440626117811421283598115580,33913218945529822276062633328780032,302259497341747719458071305,1862103543383396468003066148295125013898007,15701015034975620935930991896576076479074804510,30830530399284500837729461193286431,2535534550296296488132784038690,77376122936265260881421092,15701124026355093512363708243622823736145093420,1862083604882280523739175847669665714676526,4745360381017004949019720846663302394924892859153904789189321730564928,6106171691559056363850838109136325334160967617982140425150,35122784919703663403514838625739173859296200287793398398442751588521770554424274400818033975233081810305430096984622544102399]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 157609418879490117023014269042224251127307960045642203979516966094242630446306824239344525866835333220884298081184895083069949278442190698409238411540661421343107331169979967487704044793959592893212020573504144936134271808550326689746833836944504741315943281467889752097408392872501613065529091190781931888959971181367251010983891592948276405485712105990358828062361306646026033124244172794343945593840638764530321765565320601112855555865644778591125294605862321770632054575708897641469376920358492698248371520200602616259364179204291157618509634690841891791000355039998755302893968439647625586717545001652592982590055411198701671144706393946529933788741715573718557394463070364149256156807025269419508476426442483739289511853596254256775618719395330494120041383685225313118045891414314155043805323567408086589240493841235319650053932513410078373580853582565695911615935048707913072397935283449533654153366379702588501743483666176277952168818347158063110395572445978142978563086088715794169473424147044576587756259655782257485144131733946419855607208634593102965960443779012248448705356871629669326509931059871131002973118210016193341540955795724730381924104020456519621467770691621216132348148724372551551615466278030691702026964682601147224115741620310922419024844305052648926454832792201000374733354104707671787623134747764197306374357713127213074898243474512550023379559914383768970489430713731092835553849003755298108876831144481616517677092974934466515403187992892014887498750437817060195705198746645327164055413722585313507945809061494081269652707072480597835069171546833174451542654135051306209192178255846151272812998379702719940708056949300943719921387046682328788250270171222292009202872780811113840783324398710889081847872366780748321124535291784815565179026661574068194868432293469970345058681862992707747473136024516798522536036922389435513878940055000670732354848418706195130200649964660940467225439580671129225087782303891485998312738415262447349979816581065585167443101256758067212206195639225518590148570029882285347052023475780976811689941422990803399062366722423672437306321995324850766102831460030546805842967564240488957361615868683506710305655451114599885731546155152851810164496087644428876691975339835370129713620124381356900205963313254294785035747790320820377990542954114561279650305367777630130896804360415356181292410037731804240416012045399297159127355175729912413898932505567441318978871962034724636173433139532882426239978068870268821899032013813272828203115597786140301840728176539473362568342999329446050918369573900467292572603322224810511827173955087206837339304962977829054415268170101683798747531736699403526368851066471807663448159106502523570557410132580063355423602264844475571491844604262536272541308610038543452280905522657818379771137120881798275109322505659750816)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [170824621822420420857765284842412713015,305891439258179782158492734,420053980292277,309522350427347337080612022,265991427100954323351086285,16950243347468194056277169904536268709170914511,157526824276631279373089188930425890137,454573966370951908428522842,20121111073482033833213905880098139,47610076253876732857127429497928290608554830956024355657229695,719088658163072,3195058132351043138073296052233669863417423217079475736567172618003867,264782796933714012697175453,264782796933714012692948382,26174131924475650952137654781052340955383862348441254411263216150383306232,2783011322809391203016956847612,301058541308290038167741949,2466257062254388733014594725375]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3708650687549383560953183261368191283266496967251816735355318252464925054649348978339686335487212592416833729368139280696499687167302557088233113192615699470532765148838014653044580288255557641019528033699137267899974714961761389153432639321737045408547752102054323030343274753410865583965140748881859546747324422592248315357152436492452216280191838781829848227073283248380798090797290857088169760879164683172130307547463815896556951384820891259361595994467020104751969065613088783915776677502049917173538048116908545378363366344997248901675543231616059367238458315116430890575252990684896238581565441216612249807794175795159487725172426011408945977742508137555430309540576941388413751856709193086187743702436834811877046253147801883541307142003431050981874431060850852957262495371542987127192788054040410547300011347528074144275083771227208722191594340377111336879096800620039864016355329198108807022102199057765117361213355372224533991144838143588980862858989706071226601102176141129966538444739972903490474216495743646857471566643191706855612691667732191928181286904406676493512607498064332262242645670610337418100371100938374375949657511652521373053456876430839866932013281027912274524972701200610722948782398225173501472282108425734456537996663227702181678303943854281395950698160048469620479037951181734473262578527583104454700091075586914265965930244465197831959687584098876757518342743790502649527407649927783464076727557848564005329053188307766858508162181322178500809729449432535262880562776247350570602635327427062057282638904438412423145106970293960431188694126961750547079427743886588940198569044860680297030126422578151689209341036784169826850723971430193248606048086489381411881710885022326376015248565167286172790400960254903751837645167076704883310313356912144552204351111064291256347092994623205386442444162271521164112156951368781876528532264010381261837484254654596953217773952601769281126295910576418131049404971252390292303845000333355103901865846823679349309966183859778973254937496493621940023665071496123406298900671305131420527876724787967584525682717147113171767053678524095225032752203811063662576911511712086922468174178962805261730720519391890728423943380447600845293417417474328433575213531849998203018575286368242758633218617532705257630708159863816442399528999950276217310698897048701692661432515461290510047859691892184105979408620141120234765313229673401771332966190484834272769520135509326850693106189151925371299874566495715662120579348504379823471322088706422861787841078570299136406650727123905437674833647754117569997819165467929829250122833439458923373648421974130010961647499623525744427333211156424102820372552521687885603229027873720264419552786363590979167981332930739276967413791639521952407957921190760183890268429191918454840347462246348209685454722099987488317)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [109798991361,899408565118466,807049588385283,2466248596231732453269524751884,4576185047931004645,409051884005095,305894982708748269169420038,24989741192332542303904582723053322,2169104299258444046903465125643,379621155220089734597256974,264783239637548587123910415,264783239565479992329316112,15659882301934459951448286034929490,1290491646838488301172315793974689351772126,4505278706827952966782394432540668406237112293,5811669113499138057424694639183355649050322844542474299391]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 202979785991928837542286122195713943786024467900680541819465947920630740358329547186074549755240584282043178779950310867158140032570242581411552616087022678083445554413969272828693953129958404578931742021539910469596799914955482053378832553709681879775710865158806638280707448762722755822765267385085682761327587815066473061760898569178095227538029265234781169223919794882252902915809479463590844047153379669790727509415166856154335965883223421670857781471633985461054815558336798833864606570784123348572501607712627625460980275310247548445927450222026084618126384806294880470582105196435954355025364718692801700578988962385899278103936304141164162761437904745822557739584987841870904183664192852826675132892185431857887150769583259361305043036507062461086062718359188351641264630840031677352820882448732665641763133718347517090374540649710922598527201199351294074565527516142985630385957961735897741212042713927166610619622178477855096404009948819572081533466726749033543084095807102744588473977505523755243680466264899301207132372845470678848579478974219602357936641088902643803979148942807152531173419606311953043313032983690704333060151441232490763754302545217997249132946009086018053430148379516239049033941685302193371253736460912913639534319065907875798740570713860828031037088865104600997499998352345513237794135527686764531237125988774407591494988660460954866420123940875015417267888570760778000638744681410949829908710621964827138491941958639278098994352953042758805876160579695294530389999957112465476867213590961755686483555976636932896194379545623513515306060468386625527069239840859445199421849099698066680696853812154465795405174389744666014165355109646385595626142056227247882158157080863574946702066594738527084429522225627754607363757068795656363924616318895605491009874404591710337775777414013540199232813552958409240683299959837248261599533784381497381219134434633896010704779957027006626036546367449018998592604938301255646452980292871948517409948386964786825241720122894159572268049513718598856852586452583187805769960789709900253820507393859550255624318833278255166067845979754390918876190975079422868576989478170543717272282806576166316129798679195498114137523504864889038622034570529492781714473733268262539418709141959751320878989028115070047789752777613431791337224479797161210381405981901946179598489493005550701894065435696862409230345501643401190834689884674397054154587827972202879722288761650789241867108656579189041211974207241715182095937295940004711930338985212062833974652757955106413663518988904709129888105407376814454133292702580023386920102165447288401215581719094011684644578720227341254723022863098145351077797677646863888913200794485035850628079744633965484185558451717394230299213158312526674420153083263919319941114501006004)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [79197349893,123316337261432079590631431,8519255838524573899576574707509273,309522350427347334933129242,275169424000712315475301635097707030558,8386453215155981085496098993965037461693352069630987348010,67133884223749324068188605028556744807,301053965957243035391928429,4558058486882969710,9817854988098759859104954157508722,152341183463883870201981043,3387146615047827863366995224762,15255103661925854578414432041372850054903834817,3477168184813299906,424454711585005,4732897037650101888054693582643945489042444373572912294156,4060585995976298829747197258023,3387146615343029811741876496680,157530880867490733164287442571806026038,10571560580883953803738959282033272333322037573,305894982708748277760403783,205376111180566860277685835362585946445,124238746169395045530858444117418966957857677388115,80426164161795070421913041599139031380,2228552019429590234122930760028,2505891698349759593853337512287,2535602259292608720450916493709,2535607087173909205774525966735,128285431259261213789804069855517616533,68500467033577110596706300519667116720326251337890482145077660,38771892532429633373522592428101847115423741830592683922041247,412252559934666803587459488,61151628056168058066802814175645673889,47610811947524628188195634015594526217824216249501964950972919,10347446217322429774168527818572131314484807635232177523785315431784321849124935769281166729062911]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 39887534350077011779591345092517818457066883095754976647252734699544558585800056456946888447696014237394038353388044106335157212412403790288192840191409296793513304173636095311052547243329523142277859372343964176579636975791297846157194472891317010729419910259416664220124020918132682159561652908981656328389857522518171902654227377035292686302437268282329580840111169163028735336848162026536682141182990507783031328157650356812040418059085949246081640141567239372921355425801807054439773157546065165547100539875674827397169758953880056315634623498194630226550338233556615236541780114358144952635331473338979536754718783960251452021713682647789842023316461427941153052450421843108164028912857929275164815594589756112614030602657585213014920974614293685970890991630604787903657310922723678896399960192710535256442816192297029423061880373514232091213083307575140775319320962820787860153915759076095606095876667245358478916354052358573490704162711600965110381258751644858461513142681264084825674832712678869228852832314204012649222926738230555233733854241203156325366772880501925614132023438740373837325846957323969423303658402041707986136765294523423687612503132054328938515508194157090177425559902806637906531693076733724583991095850933634620395952939650589321572020443894761779432674813827136339272583708767362327677313854798847080020613967650836530492274123061134739106886806765092443944197509257199130894479324750213570386427219451951268120003929365396232767090256615254591793535623665609675906241758896491495583044783530752850875439021524214636709218675184431164686391490988495030530966018270935024141779767199242142817287331686911535272278139906898273861601040203485074034206536173028021919722800936991471176722110134887841124710703726848644588738185700378189227214276360091329179821607146352559266072964613309592877522419228661811860091839684538400843515897334784736590014419561254532134605048527503711199385318019721255881821745095277695090342037016491557124613376849768382249984282652223990952302789300993849215611437317306511442350786722620050430963503296657117278666151347852944291951570971753749327841010891300887842966588353302492148708627249897097917432467911496917095062548297063454067460607969595545696073162694383016142438080427388934961189315035710396840291036249944937144873368110867239748130176590272241571653028735372246755404017010466072710810860534107944472633332949311114009095387814656398659273563882879530688185661810228835351026701501349868417687520733004133287478727653600058678960967973799107948326775817930822888565455235576180416912612256061812506563618804251366749153854879533785261577072344719438425826123379462169332369478578922148791550221910912142634341018151275787094128025096376502737324521202478421408361840386861613618328932651460545847121880773524326499738980736050511484232750994028807203304855036743586778158977939193852118002144691397661972324026877)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [5811866692812886558441687714358249887337022781747783576126,3525801946881099899862286215799,2069153403848387370242970009958240874539640,3495195780149553820,26174320691829386336241806492921933376973956284811580755122168620416117486,1290473703558768030276958122183443400010604,2505862680293238163808900164461,648719913986928,301054261321358380522318707,1904770845220646731698273518896088210620365452104732058803219703927524475162733444,305891440375397983847492488,2612397857966009225,1290478355856753277482513285508154381216724,1593491855377585509448405415322494802003810789256327790113450170891260289018539001,67265703620189309178238406772966586787085944866473750373443583074672629031638730689297987138763762687]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 28372254233604438178265692222667755907693477269096158314057543103741423856547834243990704200742810856573569922612110432639843591194026024060857898580129219669310902846201476550779288119102805958025824415365614213241957750716218147601564469554414025268596529882625467493908208842906047902102687435271476753119660068468687385325845892196949798156621027937095431445865064961215062903172829845969318810351920601998432948524463081375457167239466644171632130446541962974632670038380520552469190313905794129551440412736365501872936888440816050232918085598424563424651248664754565035606384496027333399620196092507732443846427912402820411386008929345847960196939891329139911447577437624831458801245283415104048873943306479276418848946742375961857271905995617989400879473755973228121549402845092116771671423134688171782843317294076111840975928377289661682227794751971507277404249685111571685544794834225739256506817513155679013766048640780475029923700594287804751104802508382161819614999355144371826408994058648810329352496497852425097395514360732096107779796250516253588440443535447164278062721744252915527172387097932053230090019165835483920165073449012396230965034405058495736348350262707261851427450179545355988840260434014578315110828083041622370246506242809461412109042333405156013146095170873491494721869481672966091984644779511758701605801556855156820811953714007765484009645057928308724787433255487887621986259374161560431274423564779663463625846063992929563265802564145859631875775226065183383452599504382749141410474402452031573555345387724413907318149354597171673185851081406570217840186889156672075359282766982533392858954750000914345523497402411104921152551862790598424362599899655866942780022613982913811170719070271633030033235102347874777669149772142096443196018502040582277812071159127968532750754807678663898632671141811852645208427767852660482996735177016065554057397495884745186603105329640773366460215883174958512262517036977002700471856459207940513802063669688032161342960531100283844179695822266037871715146356657497414194726637926501239922351216358829897959375799826794540164177816607236921590996541962001383617063737575350760470246927075237933709263317668818098069925568235516318853170866894113929006446678022247178770266110337412439692965510441289028153484747562347264321051842665928232014526478335586563288028746344655774774759078540065514607137561156825839014866401770876876907148139357565575817827165520886855614368925214096634272009949994332536902956634349161280430922413317614684883631163324653774274416071526504688640132293529296871889982129685665640428034092680404135148840856880255013247632057358101843537224935876150405431366089220888728070867829783157241933268038982522051175733040745819612804276815096330680507375023321067623568615363774942002386255206577409038092165)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [18256367490792277119308428443757649,301054261105148214207884407,2297850062753575552765051284677,2069153403848387370242970010011019580157128,305885389230775282044939539,890612472098069,673538519160683151923443595373158019979692792129137953,2228552019430148689280335785256,3723878398533872666537685200170,168166571419654186422462383024865619246,2476107382895948135557701152050,17526131408326701844905698900716855,3405119358683131193,19229348661738178865309075703508441,3333066186584501722,3367348039704012264768180727274,15165900681131732085848289168246221209690844653,93545739805553337012769040799342008259684810239480,709445420487328424473946138735427315194830396588207610,1014555827482363252999092910191049600812063055821308523409079437561722770443000533578798476799]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 71996104010977448023788260828925666941166995219762643405463351934287809499681810896104552446341787615696910877561761579899355151339878878946016374911349376827314889226935326063507330920088433500840690635925057006048533280481258983947440985787852331614626003471482460857822587351995109449382443657139875152302884332363819032671498758425419821729644916793603783864730295818085679019747251278589107928116389257344317267411032290584089175897370888838979571100146189230305307221078474712721146423737758246585212550504050614080708733947222901513220971432825728866653846604613152117287614806308392346072078765621490706490778394257391379546660828025359457055070463985641348371464958678319095039000818386865843184732008243346829141440093182800568133853861081402910452395201002197668502155589271959371669311688260628441662724636386479816852355533857348552759177292445870239186346693537606375513299216557072528699029945706725729626695027113793033921041258145676312823997169777354738132027603140111160860073069114868375781462353648520455830299356197029360484924358634615214761440724195867174053545148002502529160474424385424477607189244065459005497535325632745153027638946622036346274970593777720586780437339947268920697246222469955168969268798443920690188005379467988041459959544080558107949688877003527754642405899105185974352971257516975914113565741049497183057122931830781391023206807200762994366040664200266503433266840327257649280356522897673123627392483984443279899697561123286399188509513556321309435825096330362975342381687934746024444989289662076421396761237285672518836921065280077479563812038217781025909048224849592056574417881108195965000586753649044311739635670362542466279088322280832384184128325083892050546645526297036882055490806521362186266887489412784676919811554077382499156680248612004268129116443746245527172291761396983129035114366752333438615291838965548242403820756342364381634541107154450143154516676921799051057456295003871565925818450601195978858743123623192964920908180302971003752441265147094988332027002475192748389954160370616121102408019104624746527182198176431514080075209126210862339677976805478895170584243892102408217185556533948964722678683321558612859844325492554918461300124707722562824256279782044810891137025316254076999061648663666994493636995063578547402779317554770552982001949543890439955022601505247024731834155436569181599006576728611156093483169751357369496995804998712276448824260426541048106494388907607467310178770567015147338840970481833513379699055363354117035177219638328546742658326457360792057980431721552402984529700868649936292604681389825853868999103187036481564244920631638167942569564068155511052947584078036176884536571170106399473206754845570006805428446613898418212060513447301543772268356122046350167989386497232271109971233432606887363061995492142505850213224685053)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [709451267430568936120483210588827901709048197995998765,3050424500311774540058531081781,47610738387737204901065337626937246799977951565697492787048075,50021243482946796779723478245558451801926168134948586053578399,61872411649162840330351719679756865047702645544166573487042218,3356895160509392583912053746759362338788900064617661171194321678511794,2535523667750022226142681247412,37783417958417406111437,4732897037650101730166332083498622736678945256954512682709,4090301396164705704361229627095,50021758404445704342029552940088542620758359994795779028070140,4597080684994008784272042793311379700621270449867180342100696106282792,745382285897973030717500742730300704472036868024872800,1911606726310340855394103799649,2535528505667036074293287661410,1001871713568108247358758692582211449007992,2535534550886862565073241911161,27389324588528393807932261512846685796746286265663618000172443857983254454,1014561794936204293176588585907114487600581391744535435859750944323557906308106840019271561204,225275653739618619248010965108338400639716062975288958890654006416238361325567]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5901828292541960955442714342271978941937692023910187329816741887978337047109319765070327673056614863227764499110691725621990612637532426594161358431118491307700033684977527287736948767845704616469563200090497865738936771873107305678520905969913212372178926552177407859854946850999484291760092234449258952025974859452037372369986602391570732621588017966387916039888840393011044638346599789364684998946089328756973112718298281442484733917177659538254993040450310527651113631345433454448305504943253864748454205032912703494992596388556911394910694443816913492422382785940646565656061596920961588301068633582349849313194643890576018873286371939749328552084053321430662831746984175200265597676041153288234867658640332490768417554178015638742471787875382877805072776911703793690056864236572429335185960807422430223528147406068398054732153540614128364670941956654389939230970614828118005314266431249269273826122996452371529480599986914080158143988400295954853705448103311645379765624326723258438136921337605667630913325905634168481444659032853480221172442397508407995771406872711147002870278073790612864895767160197927312873490616247547890721827004187951657832713362249431709658045602976996055020255477023388467453805874315233601905891849964113365491376941248665344860727266515465938319518395673644818339157454744269357989599251548183192965331715056565526681573023105252918302968343574691456646949964016931257556678549987658250301793131417937476998750054863664905842907416813304491526760098138971650614751860955999923135273004920948083724906130281378557983894458767977862234232188461581808515760198528770889188873021649888701395526640184861574976164978815038595612739305125522896253142078306052012027898161020530797104188713197508450656093386734684800285459721434104198699223879049756445685196149892239830778152800169654050429198677202136613790548141996287009647125768909957254184408819843625153651198866551897236370213608947299582033708523167871754478197141664160816009911981856284038406605791774360378740127097856950296382512945898119238796334723059309629315245355801483911461575588048841338731659552996740785997201577378950381521231689060111255592909648062777167038813805725810588275702473212092654911416013948005188453995230595131260942186165520879201479812098358449750257374480536280895439577117152058327607576590728810013476450819323407414347037197581760672990588044914862925694051590795231852167882160439310883461818716539005925140470144706646382160381814720708907144119037183963383482164778935770505889978933845368026079827937263852937003767138357259213903729321880806008020808145494195763507788768692713860177083130618557653003155715689020243614777187689046539869310569536779789415233541033390730013603987932108528111504711492579259305030520297113697562858623893)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10571718491842329055741189922418453623114739829,3837403373075574902,3763488850061724641895154331767,95374088935556215675005851153355408189515354484868,340889143095429,3837403373075574918,3981650517579149447,3837403373075574920,301053965956981317797851277,3116838429963759758,205376111180566862639157307173560791188,1881896165367383631409548013718,1881896163891229703952548638872,10571718484529871198047822668587467114455150746,286545673080018055833464989,22717259502746495952166607808376991,504130922225378620865130672,3050504298417934283138130391291,112910814682926818980105691183646163123843235393798,82955776303,990979354837798185186373858031381460037939,301053965956963724537147734,309521760131528175302455639,3060342538067312797524101575049,15118200741317129811707399958937743623284696311466230142338858524952610557170163036671]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 26967217611466735162141581432353667880959195087475811762413548643732725506309820270818943291725692783240526197998784894868437594060446806938672612171832270955885035868712196316322227611425813236937456133688010155540589979255720227039522843393800543245749096834768218022665342371071122873197777994050038289637567011851133148446215875332812645087829272184894246338064095304805707951934350514544313875351523006352296783369569719696977889445943652237390226446787801626787567093120786270510435461627712161480345509412552366448577477023776046405769335894395872192765372490768985394427076700899027756039309202246236088766316269352091602181286457406439168838054006026350271657590742668712900983662537012397552300387764521253498987561535950754235844690843675524769616809307316514338624796819602258100748061163575801751324558053948265319444337651558636766593640277708699389311130719396863470239687526324982002156945221888678210486772234051220111916707516790530187862190858890370615928438645049370365047144466460847582039922852023921084375643752862182039192767835666616166045892889239472530926433232332940773314847269949739992002076339431628369870182435410964570128620633822421233473924619739155282709422612554719175511528927296071309129972452307430264951765342872534785219944137510395508250580218568447376173069804800488458212641016418087681207400680501732303922030482364831011173389073756686093741832300499933374527900827718088159216469712144339949169267986234714330833079587167700543276757164341596854648407083921558952323941829934942625526470725075972261592572363057042798726932510937795186372433660644098004489949411980805989600428910054635376011188669979489032887179317012112061830060268114395601530357583368851449606344598253787082410218670955663285470066151536457556790608855664398606761074735644147327934471411294649741667915082022135007821935086752056026872861222383235647441731066985918424307438607888391990653280336131157712363487907928134484048470206070532123791939261495012412858813907734831270655305997823549934781368554797774797743279513189571659286128971301309975354244926190346392961880937284619389446629771380157507203192519812659747255953009162618832399916842956135954247290544104785027075228343538611571839220655161755149312346580703009424250091806031775545706714609933848284967671398386596301341667574983142530932654932446017674563125901755460220382929561200451662449365239960322168626484696475984286360687983186302697949102627571388937067468281707724400583054156984540123627412798242921770580410641598453736297342454639961657082814563591159699573862210144950823257858199254675043265381792533337870469117319524173295403846937666348357200565214312127939924531651508900943650988796925680426437251830341476833563413966061611256003652517847393000734270739809401909803430658492578718842070252874108861954727232773)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [302259202013680962824385035,2074566019273499508717020329301094371045904,3837403373075575313,9318626605574550857948623714416632442265049515816837886485,2254177295459998604946868653775115624002075,116066324010511269089522213,3723874771756413842449961333403,265991427100954293017424571,1897366487313184520693964408841268032870560978481078339941811453337222245915996893,2535607095586705433273790542561,390023351487181859200190175364142541510721837572641033115094135663,1393942805647602359794887476251837022483316,2535573240645683371664068326306,1290492979068587792729855942472220262183877,34015270759904654549590127975129815185021708499307451560098155606705845214,7552883388305960488476371022128268084873280905254995112935,2069121502376488509289034806377946588787688,579267624709469549984097838361321816070736787086313065873387959282,204721882053690035335603415049176757241,4558164046441231354,2535534550296548689711916790780,51628990804592197093495515628361090766911997038861371138782207]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 16453057327042088465716285964049934319022161449663405417237081087623315568903972002295104092265495442598013884479346302840871636252009342821551564583128310755139748219551745397366197410335317469289567190792327952430828223616073463809117707012397494311531514552755332312826283430591910306904420319045008756122394875463083157821409352612654606408809619980224003883765871360652629226843361160656125161836346375800415985882297680622744333905176454011548361975713066074055346523378820103384821929184320017769524860528215592101872963400861572253152366970818495140266138128610977218770294431656440405234994293174559431551118613752524410030194011975123433726273093468136220746089229495653563443384360395288255820697117960789946193163553058104155322838387613356728582455513994847653419366415019608676014310963858094464184877430473986575144105616120440574403956691560903308455634337950551202339088898060837966525954569414834950266342630990325286572141529931847857265341829084438288904199527124971497395426475970506639192995256699333444992957831951108547230279353502671556443836014733541688665198051893913453546374169119463304078756002320455469148410932162855647511831338539707556970428249578293494032724658754400272970537295059746914892331985005673007680267429746057099278440384615606340492051757769258909170575097609427332262924861296229906907554043400220673799190915921867674684103086834321576636891012221515801069576919356991155177232667682721061597013643505256532588812503633390336160012017078737289555934737624909900134959076333957341460664134242443707519761555322747300250979759145546127625128733400376438617027308734063443616435893442787379657364355964712700194588832930484396067729754811333872022192858648501362415682220456213679075109337200271326802300738188744394292969716717547468561219860246010243042431845869695641549941085615143724423434842321138961533105723386974490678597507878900737264010654923990362791497087224825708761926067055750521431550343724982478636555442790717333513880282730787232550749573211768265028723801508220292237082921142960625117958710534383635815328922961894604476715714485706700153705469028778076589126507029295415513324809036685907953337032670608445974633032603760186923219164439833041434483130621550129328916288977885944309914132130101202545650607529094829247312217250329417641433472705792863302993935572945328633886302435634302483897608457527856510093177559552463354597785701831690286290187260058297836218867801000226115450268810891824944329776648493172647900953323433341491613157510272782015039777647360287656301641898377227754274291828115432715494228188197991049464569089196221787756573244612049805788859528800305374660143424312363658876409348667895721130512706665715855318473642506655478739131701934991385880510045527530791458918947763372342418634482439130248878314007865737267482178419451200406816)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [168163001349093792382283032612989482009,61872926600581971754380767501384762425583927246168745755423770,1290492979961013815290529441125899318769059,3837403373075576228,3195023572736449341007879032329441915522525025566586196247126888068536,3763492480381300652296139322821,455773889440793453876884937,696978715322273208257674721511239638988234,11062460054285339962264189484096262938039039440,422944692990041217948191513007999990452215680574664233267641890303]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 29189222866731733685640751689597371743636938469037095626781113882560337719636207569898745210583921519295028177647902768305093752402644411371330874367776397639276539454020630269401769821389377457310613418117533592996263114425728850221891779947732025614726178784866950722709491888510215997253028903138585245197588514705762017751555864017816128108266326612755953608937390339496439428664409425222538217887211079525156244253633753635789179017522945333709329906640615308740705763241633821241318423925302521731188964625989574350934108867254868352688788077868544761312995122383675248155176327608889947232076724816867162014318730192154253213511223993880073502144526651223122189879948315483695393878882055221195714613405198638856353229539586375351234626641851020256826655278336022926482981282308540237838054129464164943295604383075349144276581391025531992847555789858802892529546302301656479068597108593244671309403238140622204944156740995060943031330513578120737400912993579761826513842799830378733216909765836870248369101496004257070907989162949140361427120824745905489347033441032299580341777397880936795671604895766450139355082254416518628048888438226890023916889887608139699967487605590868395531015586871852300937495405216739951672080742843806816225939345382242115270113289952339088078320100957251073200674768302947573236916700990813522163810668974956955054379917760754772678746674340887422828832810444313064109546645174597919080617944153327683580375848092827002732260848670270137005859737446514748951229413389336770002854352935677502268319279531999699572638417500725069364671214703362358478766807119447380544141085333179650880289229869288633078339161132561812165635812006266120832940823286266714080767167592869709994022927435929666696318408160319174451189297368531600050182828814036973850831721042094208916623719078356806045686613814200277006512348490193318156656015135952260127558046288983947449210046998142616428171922854874873335450817869020155620760916754579542385006155749732923315161959963502796731734047176310217662500838795450049542704025822773225841811834778163222900072144067817272323497495510636178935484285104899235617782146686631848172279820899913588172985573351538519939659362147050249550333983446377823956137748420781650166661890517540430525514434216850392564837620580655460581133655519303599255991677669534660322134716867789938982297814715762088355415863770012317267700516094012316697905526365887944817860228538621375531657210786394872315449277540570288666198789367409610699151877188657242457494557323965579256226064303091909473785606451853742682765282969803237360889861886178210120094888867208592152842549790574124825510706260387612466295054796114685389877853889839804568831797709024988699499068189076472626069068154082871120552636665589850212538227625836)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3387117599499919468162947167754,28558900489821015504082321543575053,1938453072910702956912580964302320869455375,3248636373645349568791164761618,658865095005653253226147265223776149845529,10571718470571679019475891042085910812404397648,102285489771,3773395996563116707419160852076,24990394841607100896449918491309683,128285430684726461537696331269879412343,264783239475361793718302329,302264220284761710151939733,2179022326682310212490449729184,146230333760530158627960756878281979557,696981374102783342633197795423546388788940,696981373615817339214514435456319727089358,3477198975971047135,85080409377229439161536486642496976696,94769100601,3837403373075576634,30923328816705981319685867461261054815942638280856581594875741619760576320,3763492480381300689674971232065,297423793991231607647450946,114095994691,85080409585204574687299987454724552516,26174401571661954620826640201397649716274482860448775581465103091951122276,1203380024952610533173281738758475520817001,3765460127175423850,11463955215390611946575209965689235706370373492,85080734083956028188793187924586411895,11463873525022105001660916307368661228825261985,2535602259293131164398385936291,7577316516916384375228857885520126829715418595933517133739,309521759915348796117923798,3451289535869175391578320143186155520550546469010540312037885367990254,6204287331711863772229352112793254924750402187615610779647]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2780801992295779334538818678040319230052458606541932700867367405081230937088909035165272703266726471618199525992114649425654926060170994318821455306796975186902099183578855540794583894445521078810128403469922487688592647140089380558681952938829987266217196798807301977536824352355352435939694139591725522106186567994309823449798304502687268561126182757456756032045439851481616462699540006217794985177021142813505140586503382652221689463907802090240574511534048492509251574554577366402961825833447049394558831081659148263953731017225760158713065684268081916532548789457189883410509463317117553003002139250607892865292745589417221438039084701886050849199469343465114629240973610147063234965301160938268760633345231075160658949471054364941872836651772029354829794572732032289065303633767719194850714252080450236025819211972619937515593707815146228014038670679409225588002116821781405598972045462674314403237800705210905906233486034036811659558990537533635760597725640862492601418966128150495829541416942044865009020620733293683961831106021203836821297714221333797760087693092008795855770223839382183750921731897093130542895042320695552237189524644152615349508788010420749932757195354117746703366901015621925923141955894479688039957563764399207375338604199079892439919402876351844062248611656432971391157878216301006099245344026473375075355187775655497030622086674715170592215974399368673144614804696893972740611453950240127840466888447798964123320145489097890062108227447303088177170011156123799069536567043792386184618988928111079964604933376594487861666893156754242797740488152669624178781048820183393730098083711897036639365404827184156014090677722130250968945156905798159041349324669706074918653278480149939381143851371193881536322660240531462798500380804918054497506411648974626799711298000948017546932548835298270132195177098346608776198667244626899982492969252915598895010267754452986399886377760092255966932981202752225766386924977207430474176732047013392509213680659419304121522218924871220321391293763528907737493870236415043565042513991481606848212518896360289463279581047153271505391652078212610638573909741564900851239220047923689538931024952720582426061497561195575134060420742574843032999004424522690467474390003123335431891684808012676266691367393206473390467147969988603911133068568744599280378016910475246616502908814185797810926814624840430191360196567326557053653773253506108267817173305143045130898179620358343909939571766145374045236784479919227189750047470692595878691876256180552334080373527946284085825003114562267006968071258872737301763126945722714069945184980246405554733350364283629228494747988226696225463705717878984664746248622124075367736016307041806112569620395255584872254113739304480968043315535901216956606926953382073260452035887480522500107684126659918392689474500001901667481483941498513612982902747316137700623232393489850701664963218508454607663618425012639770056251021)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2535602251470360480673655306255,2535602251470702804852938913808,115168032785,22717170371062191611217722778859553,490423798216777,170159033892521122454639489427764033618,2783029452564056233216267925629,15659832762563514721950639510665342,696981374021673505213704561492348910581889,157530881025965199164686917405495179454,459410703171527897864091840,92082583745,4017692511425804482,3333066190876326083,33208012773636941134026,3405119383649794251,3050424501787640197535750568141,297424236767143568129865936,30506011840789485118556269551827154,696975387951878086046353748768245974448340,4558194842168146138,95842842843,20609364655448620215353684926871774,309522645683343297752053986,112484989155,4209136384905228830898983680229,3525939781690832535776471955687,2476177510334664025955381098728,4558058451985381609,114094815467,499231972636909,297429254912105949810079985,3278961418137483507,3723878398533530322596187126006,3723878398533872686328894503159,3525799527848742839138548594938,302259497341747723753044219,3837530919917467900,4161763713665939709,2416724952245224838518154737918,3535703049639035739772997613825,20852793184773992594556024572426511,297428516934245611226216720,20609364694138969386035817801267475,14020660530683201468712,168832240291037100947065610041845954867,4630261235785152820,93158357358,168166571300749068176215243522382379379,305883765701093198975842679,2466271563903627561578576099704,112485382521,3333035376366008699,3333035373681588605,3333035375023733119,4558128864216103296,3486193907448854429448966289797,37930955899807081412998,4630261235784366471,302264220284761723036842376,6302382014662566931666794547769098085898051282936789547411,1377620552095894840965555548289608440494577,3410834804117476816556907088162676914436366391100990321915061320169981,168832240291037100504433857253934184959]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 88217912814141760617726782385903758858411491638323792034115557808459266343580800724960677399865756068742383872982731913180171044878514830589224577269450518708654524534125072692771195610736787282693266878802348022363368237642561202550882897355587627694838859909018669912654819164004786105760029186269666619519638709911879340510425527981803539281303608585419959273233085471169973557253034278213245222634614172511658095480120793442379312018224973801526012467344645666039787137510023754262865741542079293935859201344740052186143986133452464039129690912338581488280986800603398804456151446381489981909233588201560566266910885001596554583795661326190028388679890182402393813727060367397005593186106110680695254373902367387728067267840582219850216727641609316673051929977617355768081936794477668289970726814665987981423659479539942825856072207681219960315507123922621594406335188362027942277512727410041629822411539448030325635424350952226776342171095363505381205016776682391363658731938476120300480789075997197662440442031638732371522728958051885423821154376309222419382619872171223131741709138698654620180695460240580990461761049367025140655508403417514263164144026392380497124318700273225124986537280123345702158870279093078084580682974734461093623807176163414249359125729320388071331799047469955992069224543361401177527780733327912653171575935503853288939922765469864959080382282021551009981591853082090153207127166636199211545036601085953891109038931193223819845768031384419721435698235065511497767209268095230743815498578696543379029167523479196597501657858002170228535915973846240648100040613900833724472638261373102800872875291439240115856503603548652863564144770660783726585798656337673937388223829557568267012715759211592748002324969913955689360812668694429878260423698127632001920041671414156732157555399034007594285755261309142871246935383369670641019610281223038142371105646374814168860890846994065191660321516169403748880242117886912974191229146631937227787103753475469836364977513554296206110910248253243313591190614475925211268093780901506947169461893435610429117085217299363560505128573051245392154034545119243063611581564086050584419968658990974712448763127385952919841725916780206728858199677364774656735610788470808617698422804022204141236021034964098370720169649570440673701673920837982736130008686939296864437416925503781985759063406772188640724511015838991847373155190748705391771955720316560936079702888002573178636658506784102922328156476426895931642795334604330261975043576533817488927082284105069172475317181591920162176093578422469736641357154330478422191139863293088599940473336042304172097157614411160277198316245176629940442405319137280903813002706083426940475403039109840583821607648621121171502657774062349777503950647428481172681651562508675150744343192163045845860147206595129365768499375505782528881436090699060070519416920488414807515870129107378228075851086199148366052815485579607711910825202082838737613073831325011222624458978388280683667634786710450703952218558206)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [168832240291037100947155715022963423744,124972663165695978151328805160670423974511626730066,57997752392816078764627,168166571300744232472936785005683554900,3723869935315049428411557362261,20609364655448620215342686585698902,424454709590615,3621331758381480536,138858357155005623038059256952427912194374889093727,27585869787966501295511519565199971,2254177295459998630334310721567138338192000,1238013792173046924775879654019,151275991176763871450492139589495811400901168347883,166172729376419310438355407797803105006,151275991214870841651097479533839102558741256092439,696981374102783355926363648201103472474904,3050464405194052578085063244570,3367337155829698741366789126939,27585225980556892089276745263135516,680623226770473387791364998711780580309794,27747505070471805856702433655044899,3387121226720118195213126384420,3387305002041269466960492215081,3441161375343196970,3405066582124804908,3405066580513930030,309521760131525981647944496,411053227160635622212385585,22717170371064847978428319687916340,111411968821,4233834503991016246,22717170371062191395060335170435896,302263924956589384564292409,91546696506,4486062474621893435,2466271564641623431916010224444,1238070616704713794514612796226,3050424501049698376993330576197,24989077542822864908524257444412230,4485992093530995527,90986728831200710692068980673379477735669957802834,3981632896135674709,297423793991231611942419286,308311062974120311470766937,3405128177592974170,420055054039899,3773381488715303467134850055004,4594091650541501278,3109970156611273917578578934625,459410259945216385786690405,4594091650541370215,424454707362664,3495204576242580330,3981663711718685547,170159439827960024008608363600770087790,4522141853205543791,3477198968454855536,26611551483382469358255067009432434,3426735308124878348801060879221,771865216301942,205373595795310695959771766013528161159,2436561008569309299498160831369,696981374102783342633197795423551758416778,10385831787686507598857894107954062,277818063068333778743005314008912378770,253228318989209750445144801313756429210,1383075041367623443193712089493828352785313,6179767406347280389552579084785542636402468091781553503144,165508683236485395367398034956826622896,16771559773294259748241342992363341925238619075,1263271054329039378058343399402828031212488,301056916859651531376606154,13738658452874353986091101844847846820808375257,4630261200081402842,37931099612525310032860,2545513033604531327951301164005,46164015996698560993005043331487729326085144997018386358759265062202522623]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 32127592211913481544304779819162168994750166788586249454459825159836344338352014140478412440895605869945684964551117945611469106127818051467468265307747111203904708432786859069627326723240077335772975027297621727792813289605794956039612287640461931961167993380356894576203352127221056536264190014491097075530243677196030586453112105797514687932454904369782139547814019161363369180981876152363132727451843947325844138288494369498290098841153688329021916510456015710169226425926061600505937293857781889776053253284468079451406284762734037691545152786930008683024747760532111809391966238482583216854599496661494820864732382839702204241551839334492456596521629974340243413660044302510134991696783839276460980700745614065771396950951783262938667307862150675534739193606041505651635235769789335246340788365194128517724174752942271438744723752133331091395537068526158666025728635776980972358034707773476720056948159012594659803350915485413889511078744285732740514147862917487002955015403654348957556050999352394114139692681886920428545948130653556745754483308140082992426849675782868622060186947619204599879313973489917573115402307636970415072077955729826654293141519811647592773270052892374422027351839657410307199529257646593335124579449999525083170686519924125948688128637425431464860175655403619090837301442959034669921469573618645721422459768526394974619990035919525126636504804394027541021575651695902926532258279208411870050901469894535022241720516509666407075600541554975313864586616192352795336901570338750831285374112316768919503817654277377522683736745496657139144882715342180105965773466040100107408966522588198515547514908896959112442211263402190572672174858330612809180583640930928082682541859996215288513696115616050520688606664944085186533577972604174541138928268754150005358509958092067124131642933687408330320527836344016486815425834824843186594779024661870316657808888816272713536142640055959232193139569736130704669948731524040445511664260707968590973179032112538468259027805903880690467957178041046962459596502473740399177524297395925549247314955661455137222955682170141073125926509354522502342426439443168832390939244077364601174670871791101802342466402550900974686232140730148073927764118582743884806296967274934013914025446669124535952186595014056278198649111037932877066888092888913156992279803357615168399066129857611794563878315508786136210963005215839060254012209051375117685465298550494212825364458857478883437782858767486999562280546700648306894676798400688077102746742779105223245559383857062968089861565394156078259803912906877424294591510822960342594830777513790178266298957716033874729468902383729597253715558337484862039674585217505591835140597974725741893402238491358659570816103584784149476287727764893850470939773920797011409941684390738470249386180370781392494501267148588987624287950101080290546780639057521141810154882113224205332240825324422124309831406559432022288013509182187252567225298803868719328773233316453438684339627044844095221)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1140486101641300294871072070384467684476541157589531786,2069001871613439331491209910277582359248017,3733767407458171298338078080146,85080571874225819489404729243267120277,769334107087024171535950797904085820927367948469419218,2436492093598800619552056556902,6302331110191772980181045798246537383616681866996744863137,459410703171492704633404836,2069001871613152124565949701737520034364838,70273907758987078580081382040280861777888325789789454135435192422898142833841638741183168351140724223]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 254149725444069706295029119270411100236530332870317179005791954187918609004781290734254242569338971049462966010012560176501651827447299042426710348369810806324396464217990122903338684297207749459543835044872642670509968058803956794265217267525863649474496936766681173430410870221404110837625730255082630356744574766396437890176410644279773160867117057783962899377653716614615657975484729049941409877716958612008308600104391753675323000454277621260962717145309895984870491469203725177390875806991488264495198636303559448465881279652279069543751252148088148783005963314186628858822416424226468410908061119887192802542774242763376100352592510231473984595913050208188052789043978781090000350469987308889277194669038612650189304980661003487625657370230615206956698538064894546284358054470761104086233398346268158236751025272419349651832608490092697729242649916857854540117711508278715075801346992839092685638560158068198255560989646239999363516330427089979255745994285463900046452031768071358167357810352634588948901504202802847988038894652688390167202142294906765107153935385091837304588808005876835591574445845097955469945738850480107296801036654303503817858245570222006761925879000786999181450847528038189805090135851121554508696302027512926501166929998478271713146743650308100777925945623300127927815240503073354121941456618295755881170621521839388657989531599821017593737382576526433484220747663690129076593855878815052859182310201412221035651626880945983734860665147588585274938364679747389679801553707348455068201371016495770398137834075838741837363673175302192455150505381688063946787540822797798208835323422802529302161392874876716342180648890712384539534067045268488395891760531610113967707837534729459389578296301929214246383061975741490465081968734357330363663756936950325486354748043494302979181889179295986015208673420601167225910665712647480162779004422437214112010380174011355537832941470266781263805716841596310480182688586569305572877017664423639463645473930054360312812088154127398086603332005515114044791178418683036178449936120203739690311714865384888458941579285902603526807257037255448259017875556431208297275523709437949512158476988573851417541852252447452915210043903940143407371231037681235471361537827918407731128257095893022813010473266896346400944768120445830454973724124068190010590490401858298538658109058643734180216910408796911710053036002713985832477506811621003671809343293978381578942799279233888271112324449520956899738531291279067132054930902852188001094214895854329741299408926677505527217178631806271741536941508452168010410683454471996143790005507791476472019986161856213421310557244307518909518041135576288898579409231783114894368769240263491298160013533862733385429239734847119062421436977365127695303572401952370744868652175830302366548055689970969646040121212930045)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93912051644718631755239633944639635252865495875092,85080734133473633892297092431633595929,3441161349841501722,769331549459158858408527091333088577186163288540069520,85080734143412217483144067690113285777,265994379336696616186166930,3367319021352090692770685664916,37487801590909165715093,5709649634588562466685457512686467351556275862,170161468098633368117965378314683989656,2535573241531235173581372374682,2169118801792369731151609609891,106577575589,68501545850562348212534599365069098897004199536909651628736197,127892812598385640477007882960238261437565106077390,3451263203174521261592005104809608589165178844179347378751921409703755,40861371668159668497623019035863388936560641603804909534795283340718128996,2243309529313166377741223994925479403077479,1377620545199251577772711263487414864854888,5575845156087679466052130011874439086314504045,58588048203174784417647,33913100087572523981766689873870704,673538884848700390495872496288537375836680875103895419,30911422324189375053318440138456957,2060125676083438259979530026879,31731876996959236308865,551988125056898,552017921392515,551978998251397,560818311544710,552017923555207,551988126105481,4522104467393167242,560818310430603,552017922441100,1290459744149397298965737146865909377023889,38655737746,2720490848776896405,3441066791841644439,265984932693971523392585628,2792548443888697247,2792548452478631842,4630252435397296035,4630239241257762724,4269685146033471399,4341991242584178601,4341991229699276715,4269929250499739565,4269872095491932078,297422908439403290253017007,229723062540984056469471152,297423793991205219368386481,261155133526670053709987762,538793985327028,538792911585206,393639659978680,3332782485469413307,393668919443388,393664624476093,3332927621004804032,2684330109825728451,3404994011135885254,3404994011135360968,3404835679313477579,3404862071351427020,3404994014357372879,3404862069740552146,3332782485469937619,2684259734639099862,3404848875600494552,2684468648290828250,309517479838120816289791965,309521907705489559727783902,223660869926533203548225507,3332804476238839782,3332927624226029544,3332927624226488299,3332782482248187885,3332804476239364078,3332927621541674993,3332927621541150707,3332927617783054326,3332927621542068217,3332995816763441146,3332804475701968893,4630177654647832574,3333066194098864127]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 588195342327167909143895034874217228217220205672459476813802530851468547439630216475477691427594417169811460373569982543528204200378519640608362336285962530759065281752985643104666207531170978396900136679214879305074324484403842441956567502864572387572665632289586448534718516064167908518929637926349937236876196421849061837826346698330983259352426748610925746116455119171548812727661512436064616939966006495840016045999366280250958478620580062440488728523957866828279792897380017189721870902661494349736138211801574255126814736787661724234451350570505718197281055245061555665048255890225610488784367297404116102361720559017478215055219979647807774825241348753492463243028186621618201214378560189151726806446363450197279558296882814675214415693806339446770206397498876334080714572263500598342365308887375357485959377148308601775328449387526415788968473885348828114934225849468966595409840552121937909449245390053266768512184220494448752203461893173544319206807468488238606162902446396187997768547248759702716528955264293559003725845373416180995053300318489835701210738976386286792121727288892093285515309857772015525140934251430043831842744173343493524521793112197168878417035278471421461616993307115629998239503618123282620914649937582527853760863728627040764381528064732820880559070215091924447891116586796426813784157775419715279242783582565620125952043657930126302320632395414924963352858722706751386045034223396929763252636626484465462831536394729455884012981925838272161160234098867821021420268416421442182046095106188301631809225414132819680800562063093421743856181374354088159521382301193534233163445176297745413019159635903460309428480931250262768373882236858550664454690578022939905694656116518087949403190596221544545178324836581723138731427045703453862264417689709475991731550356511866314807476440680527843331042689917388346871673350892747665154422903412569453057034989470804957297067611382357361119857632802553296225801830304341930490399625148605809541223273200070015990552225780305740969266070004043893992380855575259205944702458866838858921940206908732245590958226800790890746494720186982677754376269773677739675560434817963317581929437427729091605258917448380312865979770889976141781740380897834606009359148456823174818242528200668303668004078291913601119326798061835574636230607974281937594172861346067927060045898682757060458773065051878460190870557788570507654445575203064305717539400941366565832306037163756694350996743859718202864220480723633840300371185452964700820537134760040371780170129778051010268081151953141118288010172827771288208609246974272322153519019097107972830951345163739727797400938219229069753478747202468857189072976209203128101818684829632152166213880107514288017762088336954018354074808548155186600921780805174124298505693518708739634007752546422068861366315715860946777804187063887394855219166955734292644489726540181523236368952267817118470262530603513983565552217003542410442044913028368626282191829666552676086246448286146285152163942185067878072542234937127788466624765251554978097467345981969150352433849319772)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3332804476239757313,3332927624225505284,3332927621004279815,3332927624226422794,3332991415495704587,543220755546124,4197862846410014734,4161693307070857232,4161693336330321937,18743184884578172395367490041167892,154207973137318566599942631497210282009,309521317409705596817260570,37783111678449780801563,297431763849446150641565724,309521317409705588227325981,297429992097112816213442592,280501489100014571170840609,280502669691635288582144034,280502669871779273676963875,310731423748648021931376678,310731423748639225838354473,35421513844136748564524,310731423748648028374876207,37487801487529836527666,310731423748648028373827637,280497946928769688545804342,4215815705018679351,3909388385118863418,3909388382434508860,3909388385120436287,3909388381899210818,3909388385120829509,3909335605878341704,3909335602118279243,3909335605877948494,3909313611885723729,3909313615108522068,3909388382436081751,3909388378676412506,3909313615106949213,3909335605876375648,4630212847609856097,4630190857376514146,4630177661089497187,3909388385120895078,32025277278949947916392,3909388382436474987,2436560992923785840925771284589,2468130936211652720,4341929662417748082,4197792511221317747,4197862859295965301,3909335605341077622,3909309213839212665,2416724952242900697401803423868,2535567196015630295672784437375,3549021244724887682,4341982445418332292,3765220415117738119,3549265336306253961,3765328172625969291,3765328167257260173,3585294136009572494,4161763713665482895,302263924560206653369106578,2535528502123531807892299989142,309517775202445088764477591,2535528505667036074292213596313,295005647204097173703245978,280497946748621297888280731,4017696907860131996,4630190855229030557,20852456486847069137667561306669217,3765455728054517922,35421513947490841575588,3765328172626100389,297427631382417280946880678,280502669871783687829602471,297428514592096689406623915,297428516934219210062250156,297428516934245598341316781,268413411711666180753932462,268409573888082166671753391,302259497161586142177214640,28042438072833595490481,309513052259431098070614194,309513052187373504032686259,229723652944902799149252788,262354761052221473750302905,22286297262096659562684,22286297134553310740671,223669134067878225427349700,262351219097215336421572809,37487801487528225915084,22286297262105249497295,295010370147111172987044048,261158675986180504375541969,2684330103383277779,2684437861965250773,2060125674902756356162264514774,227304030166014491901706455,265991427100947726281359576,280497946928765282983100633,280496766157000580476977370,280497946928769681029611739,222468326815498380091080924,4215815705019138269,238187018189007069913596128,238187018189007072061210851,4143749314888057060,3585291937254785254,302263924956694953518252263,4215745327683977448,4143678937552437481,21253117435791278915819,22876593072465030004974,268414002007485336626479343,302264220284744117965897968,302264220104600132871078129,37487225026768942121204,37487225026767331508471,37487225026768942252282,543190959210748,543181831356670,560817237672191,543220756660480,543190958162178,4630243625345499395,538792912634117,538793986375943,538793987555593,2720363305428074764,2720490857367814415,2720490857366831378,490422724477203,354083282632980,37928757881468377678104,393668919640345,393640733786395,393668919509276,4629973128035975453,4629964325499453728,4630261200082452770,4630261201156981027,4630230413756875045,4630230414831403303,4629973121592475946,4629973128034926893,4630230414830616879,4630261201156194608,4630261201155146034,4630190858450256179,37928739796697901482292,4630230413755826486,309521317409670403855237431,290176585581998174660510010,290176585582042162642862397,4197618754828648768,4197862859294916930,4197814501453873475,4197814485347746116,4630230414829568326,4341982445417283912,4594091648930758986,4594162027876532556,4594162026265919822,4594162040761762128,4594091672016535890,4269929237614838100,4269929250500788566,4233830075610841431,4233759726461403480,4197722126369964377,3008763006370988379,3188915809838973276,3981454775251976543,3981454775249944930,3981597725988634979,3981393200988176742,3981454775251779945,3981454773641167212,3981393200990011759,3981454772030292338,3981366808951013749,3981393199379136888,3981380005239603579,3981646106112901500,3981393200989749629,4017696893364420990,3981393199377564033,3981454772028719492,3981454769881235847,3981393197230080394,3981454773639332237,3981380003090547087,309502720425236019299500436,175308412312760893750133145,3549265338453868955,2540197327416476061,261142145667614917404672416,309517775202462693835424161,309517479982482315373724066,309517775130387494726549923,280502669871783671723475364,268414002115584923433714085,2436527147429352313869361103273,17850659863081540034744737921221037,2179035627817300534069326528944,4143749314887598513,3404994008987877812,3404994012746498487,3404862071351165370,3404994014357111229,3404848875601019328,3404994012746760642,3404994014356586949,3404862071350641096,3404862067592544715,3404862069740028364,3404994012745974223,3404848873453011408,354068514882002,354068514750932,354068516061653,354050261139927,354059924816345,354059924947418,3188867411731562972,2612389060799119838,2612389069389054432,2612389069389578722,2612397866555949540,3188867406362853862,3188867411731694056,3585298547746292201,4017421998009041388,4017527552736051695,4017527551125307889,4017657310945821170,4017527552735920629,4017648513778926070,490433461895671,2436561007091750048834761015803,3440890868370457084,3441066791841513982,3260951416867013119]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 146670222119877356690543013668624118394109253871656773904554682631486315809762982617081349756049340091650056146895618919599540915930850463601660174721745636723575392880701706403354122982278315697632856717045268785121937077130741654666330099213714070316181025710905195819919330037780221378558173101345567249933751418108877705835236995298370408898591665056334551076501570043310504426168498311232266465520122757849108787754750537233859313348634022399125355011385089058164930444298871632770554286366588263843600691158928407939296574359951434915556871073447059087521616527892766915394523224777648919761887878919487004266445761091039075174881528351499466598982948451663301232079497896784376848381462623892244561766233185186076125562915166346801767866391369543803716716874375527750975438142336728947603444394657767043937641033328910546619020471557282712336664074091048243495248628456698387223083434308004770859432228855058058965476804886415301026768533012964264261351952253579647506784892596184713330741618812876138817574063705444966913212539739833047748878399789956677525127098314634390207719529010049047742637711379034938481471637873782758176895845149897123290863887365409660075323143063047160057195945224759209874690965658802315718767775551898643848916437631374887378861198742211673834494185608783113482852373936920301707979528996728733798499559958924128047640113743918016419602153542672984808453816117817188442321780747454966188992939790485123414410638346515407981569684188909644142811016708620659663856686247401610508549303214704347902812376487943361948474210855046139089700508644215532395248786665367096663106102845777558566105959158877792334621972895573933776401888831157157348355134011708814641876215915075116723050563940101342118829318439964454668091301323937574895884939310484790069062303771075121346730010472344523101396101807662767864835427313735155240231255723721642233824741532094259430221930088624862589931536586372659929530598903669184192578325864378689949365550920385237106034004346349813066193935480957194732378336004554334610612108421494632450604854848968132117517739458926155419038918333643254581203345237343214023439392226821964147742954013153306820792023077332948158276270461439305480941568986287397457594916880078374796426336422341865712433996917792346415300559928221740620711750432440755684987736107446919117965964221022436882886490529309373923180546337873633204220547875497448740826972517950556960938308145569527286352382797794159763318104043772786372178133871225812467170664570894889647863996097890674072940178470617543787739489339842370084604592344045781729724954053438011315044718410624122180174608427478411639155776018854841268594928749325996869015362621923699810367116668507682783513787322374357529459919238484478774410687014597428083922969080720724767405987204906441874772239062962982223684326686916038140380366995119705427286610674051132838788081002601695114843839392484287640480936563424058364429606774581873615248252939352813972326134426991381015200296064833150931066715077160331820633726405132050247154229908375706184949120108706857737664858964517465378142414212113487303063478150655532599898933129309895027869313903568981706385716175160177024990196399798847193925518614721210382565211698422364126792345355186788788000771646970227744000079140696692900821553698108255303958698965515291262691664160625085316416275832270950225539632044191949497641885258368662789889787903840986220498193362184711917253552578760896898667703466797011816793127171141598765976017910766423205186345678365717736580914932935416090482983322890079474548832429400894938979532648166974859857594378130751506538755237646493373879378567372071547495764260971332086934588460853078922934788899588773022079786340271365781307790936644093)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2684330109825860097,146294192876287137892549124,2535528502124990996161800454663,3332804475702493706,3188689285479154188,3332804472480743951,464018068881937,464018068947475,3981380005238030870,464046254801431,2792429696632898073,2792548452479615516,464033369899549,3657351731121373727,464016995140129,2720497454437581347,3549128999011893797,464046254604838,464046254670375,464033369768488,3981522959197946409,2684468648290959915,2684468656880894509,2684468641848377903,2684437870555316785,2684437855522800179,2684437861965382197,4269858886320013878,2792559461285118519,4269801711714320952,4341859285082718778,3188924607005868603,4233759698275680829,3080820601482789439,4233759726461862464,3441126189897171521,61872926417994013102834882655939417791003137945175560813167170,2684259734639100485,2684330103383278152,309517478973429688373101131,10571751127043862271124834160488967825479582288,11196264586626123288519573741101959039457051220,2535528505667036074292213465687,149920969902723888268984922,20284588632009403533236806792135263,297427630913880183925654114,122301957790520168120546486126290289252,143571552982982603536125794335291359848,37929946884537971360363,2139353836087882364922662503023,2535523666420253364766616339057,15253956771385234015140285533536883,25152079655010832290711485105259125,198282134559812185060819578,27586265879205292035013291006378620,4269685146033472127,2139353836087882386913431929475,15416453739950231814379272806875780,2476107382895605861988705387144,4017527549783032457,297429992673582371052733068,2684330109825860239,2684330109825860242,2535603467921640862318437745302,286526636040133987576201879,17526081853240902867149067954832026,3495186971437515419,2684330103383278237,157526824236959167610742346453855945375,2684330109825860258,157531368100937560318418011426740683431,2535598623363853195227310604971,297429992097121618748261038,15255103658602459515700996044234771974249464496,24989760928045218410403830220604082,204721881687186038936824308938033480371,222460061232799144765309624,1584714380181513557326854111931,2684330103383278269,309508623383326412218057410,2179028366293011051304884847302,1393942805403856879120844205304995382182600,18012958763662678334740471512711884,222468621927286778945749711,2535523661107591056144028549844,2684330109825860311,2684330109825860314,149920970281085635697591008,2684330103383278307,295010370147078157573047013,309521021757150925104628456,2535523666420253364769300824810,10141838700878394271466484942127853,222460061196770348283216626,309521021757150927789966069,170159033218937864742479990513139073784,215202078700186126426981115,2535528502124540636199600407295,20771604091377540020564399857353491,2684330109825860374,2684330103383278361,2535598632218290346207700861725,3981366808951014175,2535494646297624510079366873890,4269685146033472293,2545513027847435536416636584743,2436561002369383513182115218219,2416686261010268033102642430766,3332793480317780783,295005647204097173703246640,67599803537030455019801623706543505134179259663153,2416686261010268033105864049460,20852793179936813270069518511358775,3387266302098278714205171073849,151275991214849572623891693622810117448823430857530,18448960055855536816957,6302382014662566931640207066522772163902247858790628344643,302264220284638547669566277,2792563836246082375,295005647204097173703246664,2060145019929569753386556736330,20609364645776032742297244255601484,309522645683343297747829581,168832240291037100947065610040500765518,308311061802909498501120849,2436561008569309264307074974546,3495186971437646675,3109892780635281023997754360661,20609364684466381912979377129997144,281697426664160543833867098,157526824236986974971187280931596419932,27585552825742073468294968369890142,499231700075359,309521021180690181393105762,18466307484127505516975880453509367814966625124,2436488465935195234675234456423,229723652836627264710787945,18466307484127505516975880453509367814966625131,769327527073665715720909559331703628122946951096976236,114736398373485869620496186653435669978919117669239,2535569604864105482259440485243,1238048853825864983209378202494,170161468068920387845521461627902116738,214421138726277545311815358157001845616131910085883367643457420036585168880529,1897352011202914841471273517162857602253314578632649669517073482551130853793907675,9241479423109193580881995712379431393127683242525007941376454760235521536889211509111730084874351894931748848304896885044892011052282570908262089727]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 4490700539755403860149604160928552473193595213341397273017489924937370391321523690964576895399806739120525255664419544442416399073866184433768657835398082670324907316905445497152663630880021992458711844856752548901223937231696284212135613066380232139984542675912587388744532252500965895204214454112738496793482866365888943197998319656788524159075047019245992159307047190329163218715567867733171369753859810214144667964486200884210417330211720450110614801494076803403020768458753269105365794133858457003402340005673586454672058325791295697819818208569345863405329748956735767797434293954351616111647738557647927230815857610553653894509365990117121582391059975090237155081241107582187071419930145964728025425374897308354977451755662744153968480882853401554202963864468560902239491741227507264725962948727748138704806121413723766947183408845563068917852535498623709643606083800935232298667826458918854674059164211968630268757450243686560376888640631412197214477396954383630004288069057073434333196981014312013801011816264277782252227974150317092744581991732019518429005308009786272011020734657953285200500191864305381115394412465469985264297616683882281714825492414012393796526745798123565202423871850914832274917462348614289010930876947073593377327254193857445997458134971839998234660985918153304902097801411864462402167502634440227794997498518077579776513063808381091885143779844270717479445793949027877937149837230142242732185180846630120015295089381579050306616655215805827035179033062161713111792083110222899631014111516824015258256073897012688477715163511825509779843781736014264741859390803872472974549317913910430152937310956375835356938911557493585306329865944659246432666368584706947665759372043725917810348342174435104699876618680150273181798607034275435402466535454366655518816537647229841165092055186301877660359036408201871936590980311652711876369988324375429192047334868027254597147615309336561297320711371638778706106880258971016605371062009563186747242344722681571849976565453668400823578054711765394698108142558880630094245408019801327306182393490769821837369934366040531097515181572787689723295778432963028072566993899536013985906805750665254401081393324239645542811348951756582450465392686644877376430328426130022478117795236301310621422346214461524568836927425457662527115435551341224624284884270817644498540787021251933239748800812330205430499232868578929627955481565865130911558324408616326624885514846947370495012993193752449269947375440552300263908150677599112460230204782644353510064754832560765672612814096080692177555236099927633025537092184916400491784463379176505555731611790412000629295517022010474133502025278046299760202225890181697182894010040160788243230350720729418237075954523204911251710341486481353504021836473983751347034997734923317651270397083960043326448765930321656137280311329410024976399789208749912508434861361215199391434260821115434900186105414418588759179622804913334760299372062380095582928455108601657942132314714666651590055766024641143196049164943115444539481422186047291124149406025180168436941849261339593301037288871532042831616274014786661395701302742763754105179353590859001543101470708338682999876801573511267323084460302188488353210036554980531949979666119590099639652107743048024142864156859072184539655958358405876108070883069)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [47609561275496182238968533966507519640241505071314119615628333,286533720238429419238474799,2535567187750768374711600235573,4017630898506548280,2535567187751218787452505572413,646597561524917072112302978412649396959350997580923967,78930366266410857151555290707096860477438258988114,12692512971774623499351,22717160450616915853605900854641765,1361286999214213096197931830992633693357159,2297896000753966927442720605289,1524528813889644065767298147459088068658285,3773381483992360453135567307886,709458207020848950470703043239985666239841095591281782,1238013791730325067010071741559,10142403271655038960188458810623096,17858051731749663425657,1743213024845627018571385029754,2476146073244380346104312317051,309512756606876441392727164,2436488465935303510184976663677,2535567187750786389109841249408,28042366006442390668418,32765381086824289354884,28189219284110676771974,2476146073245118958431822562439,30911303466232076759022496683541640,3733767407458171298338079655049,5296789533019686029756667299489560062729874928614943376539,85080409288095339662013562504493024413,3495186971437450399,180147804741904359278658720,101210375329,1862011735332622067076780934313,3723878398533872666537954624682,170160656752724358069027035661809796267,411052636774753270960899246,226643190928295174331940802088114209977,21252883145267837027519,227305210865712783876408512,3496082919915378285557447804097,4215815705823986882,642515589602803595958676154051202298627268,3733767402735228284338795332806,4100204916478988746560422626505,18300899646328599659722,206039913505679740117301949739347789004,26173633107861011106848799359441084516649156204487196008188769614814823630,2347412400335178139506782389457,309503311171333766800884949,3367343200311204843124284343510,30831451430300949071137459317654744,18466307521345889250371699909863104487543948506,2792506679895147740,3733767402735228284338795857117,3525939764424463910002217862366,2535528502124558650598915491041,13282808782133329282274,1197918891975525119661934657561216760562916,2179001770810963632963569206501,27747534806420633621568619306337510,27747534806420633693637208460543207,68300335483667080388884253829968000705657047905480657463035116,18824284858377510411205288843822317,180147804597778173133735150,37487225101557207549168,2535530924108971113908731659505,20284737160647703765692277339342067,229723062540948864044319988,1399324177723630321994877595137250693891325,667526628785765640497027632881392705250127360373343519,168831915178197259782177167172718314784,309521021757150925105153314,4143749315692905763,28883389355890008650011869976872228,2297894797731898208273553442087,2179001770810963784696173839656,15433313609565823836694997564645464790700049709,664309612308520435584188337802003962610991,19960307793079966421883437695452466,28040672415461680235828,2436495720374529804071376504118,1881896164924355467269044061495,2476107382895786019169014334776,25962752021863400147132927416747321,2139399784124527906050296530234,27585225991437814779633170419172667,28632265467048273003836,4017630907097400638,163514841322064001615516551476487963972,27585225980556892053241357618431301,37782823236932497720648,3763488852275514107713965409610,81485362583911495207661787848732573756943439381889,81485362583898867541701831147939987589870776108435,215213000181497272615191968,811316249306900857429240871148999794279858,85080734143388035129756943588486956471,8519695984082171492766768672302446023653672378,10571767498481689548234424695719167571421709810,421298583158014758300660640698972538172193469809559040985186223615]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 11952772245141215753433948764315310751888966308389714538761337705860664187512069789659737721482247983245118566747094436128977006416723107946174500433802174285917439189528666294675459712115455483299104148505762290156664976173588278797722558310119531913438111262656808511602228606094358295817198149330659567492830735797777595993131185143697236832162003232990372850820671434081181292775756928058725118550737988675646796044571242767294823929794817075250251558689851768581703550493195145940638301955134826396256481028115693007346354591351124943174504497839365512417370366436365738454633584508417715877257842191445460034446685576787021357389880867662145431678489540548035019661952374692646013018564532561562658383387507868807559890900078212818202447461767185204348746848742388187273259240762782467990448791491767570235856371809739958053827688899215947438608493968319934958447676184234165365332419940176625164795549690696823351454396999384701349824872612947086304721802882810131215779854211433963572091509171746466601383921288402089886537155987299326869302806627078861853420815400165168178713446801613865835769801339246416471383575910438607706102530740348519031703460874751177149589796474970691235684468644579247794579231741250251345307233757897513788879036021634207452516657127746341538947256570118816462315015568777805694707758133207744161581601511631408462892574877889923519363711298537822828474870162130571319636598094158080553090031911158953201053624937410450144914817021346004686024541699718703442608102436682161203469514919564859685466774033757775638706999662073416772162474154958652425200315752341233947667993264254713112400351186832132199232707439953470748624893904207634402571831832304063124312594139227084255016320013514915708764809738996525196673928164885475094787723502733919081601685129794471241091056494278252953270109998402259530447445489081738540440949733825158635727404525792466671211527264754513150107805781889717799902565637438944413272677047157431459567759621305462595534937388965500375573825427544682082091457578362135222423799532119488518658884494160832907671134875281977660314135130367549660131358367723196969499130492837484700112913099017174714420150743096961836292108213831850978006546991111566451948637422724924831964066001116076014099151274994637390725076942602649291901062999245441900086353458172121066967123473720356511828476441815119039582267649782743176326920515090466495642390031260601709722932000182073593662766840000306144916022886549748472302807399391097276551896099628301575852048277068236272142981342614445323508486204285282441633248704717781873985058463132696662896580535307166766500798822138105804624109128931707668358991810156888949683639491237989500700928882976922806281135933915587566680555462802691387064201734939038425201654006679754162472835945080676067078601333280942059394324499738872491027917140775185867516507370579887881238625533223412708800010836113745035155310907548782158192477410918682909391518621094346499662622104608752940852720967554702639845031117365277894733386776511087142619460851391058742411722612264658033088914445185816904831970334309567685175643838141188462067468771987309)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [25962752021863400147130722219247119,33588938105379061547684676461807277,3723874771756071542481411688190,25962752021863400147130726514738944,6646319050536228330967472233524972126953424664,1290497628364469362310030395908933666359093,249905248999747462091212986559145232184,225986365603534356059242272708207724346,135411646656250855805175613,168831915772476186308621453178810943297,37487999839433660843843,119848754658780528054324821821315205604740940384068,85080733965124669472608123210735699783,2047364698541441415172483214561370580338504,22717259502745167768594296716543818,22717170371062339221214503979599691,22718745070691584386488228943382349,2476107382895605932360134903631,87786899281,3801394362704545619,1344879000557802722470616845817822044637015,3367337155829680722567013484377,309521021180690184077526875,2476095288618922563323662321500,3723878398533872659940615440221,297428516934245581159384926,226643515635068917960173078364897036132,15210284363557081751433864475798587059782698859,27586166850049729907865421857048430,143573581461640755020434902707264571248,2254115479218380344058934179859904699451252,85080734113695608074202036423965165430,4197792511221352312,295005056547748127702665082,22717170354137377494408116400965499,14273816440632000892361347652836554350779189116,85080734143412213646149192186953713533,268413411711419864377476991,85080571874225821260364224518276401026,12489626073905434418811986734981910620633974665,30830500685095894815816463125727114,4314108217450252798949251545774889275193896077559929369602415596881821,1238062154223976492112805775263,280504883805261307874396064,170824621822448219066499261798766364582,2535567196015630295673858181033,20771366402056803282831449729025966,642515589602803595959118929954367221745584,5811714022887717476794087896028270975290367497141773715381,1897358344908685190875407468306051409213235557545225874759264050311676262555109375]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 5347193721861335215886040460191807423664398740166050109734270653777587535817639839907457282244511823110285103754501912852935432276486336859298585648301635007848028716703634725369654633630004453890243375161771434619282754452898003956042322518032052380997937690131656359702965159666370147445492254065351825789313310184702129019365562344984981138777413050740051284851746382951172806511286682463047037007216844807340113708810811763339223099421129788495796162373041362721718332702810624500712741756106954927727158186025847441123260232171693151924701958050825771464352030121434539984433099382266461449393928966705940468936159482465638016751533483346414931425349542355539678674548923548887692596248096469492673337979997343522420452475232708005081177417050513236036789243417659361257231406784743927712012014641166077778600888980764158516321992007068507553634543948368832834444068438600910912528982924418299181520630527005462420547194218089523762739946132574114304463494558223704916190809530697826292113309662940094999274903281663760516904658535576693178843756142075907551380291298137608037306357301395885512096205473232849160282175503962982781091191177069943058043935707078416778009052828306323714497196495964526839232514234834644372187263572964759774250534510799263675180519105358550389217399866484386675914042113380768413534943507478017413962242202218568802960278100822123403738243891921444788736811210909757256929362621118851160949248305585888881906846521549008793073914512615949029788598508455045749114682650984724717483912266678599534434237672282996495555853882352560117158046154261203305124534338704212568009494337207170314218385275324405816143464554284462806607216310851177316667367959835836220477989487193464008446683076955020281597613474554636895586946303875321415303776735525526555858963003858575330099907787864509090151370205404937569034825805735699460526071518044721002493504277651327119504912341375711691120047095092001858540930374692987595736196673854410127232119464937116349363691265748134094046679909428129144555798910820595203240956142490851520019363611487540305177495212199352509957909041853647144147912202905298595295577243201890992208876770867966199594222556019520708363011024395552528737303543113954932126617582930039201635582545504030466808197832415586906580270548089132420457605692618591624555986921398192527727740067436175781079735696570580411832893346869343295219189683292526236539988612201315510938570117548352368624876780251852059719726169480387985340302635007542735064345689020877694148300278251682103577246121747547518186643268482712492012626326654593641857742027151267641773298550699283481893292803218438720475208594635189359593067284026435793039795023231089217722597939952012413550047727512465673816187179631955303157268827495665241651212958866802428930553567318221952449212041900822291398613588853713482863514519504983175333629791970779929311723025305125945978571500326438741824509132360683041182248220730960525164963708461264718480803183595722555615795534859587851427639365992680)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [231611126087485985214283138220953541163725043483269424358283730708675286583296,37488234042038050113537,234555518669993259003955214,3723878398533872664338930386960,109798606908,12397509179584054872203,68300335483667080388884253828020691313300201883937737479702784,105504950608,17858051731750469159259,14273266467229236316095108968782006500115368291,32765309020433084533122,10571446224071862673127321363726947189215086979,295010370147080357133568417,2535528505667036265609921186212,295005055827295342827358651,10571446224071862673127323429996483819447667190,2535567191292543236859000277502,6302289216612535953127676483053615498503150448177354263039]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1242667751647779769278790676394985047839300513782508696251026606677910900566381238826615961492081414372306192680464685823710485169049809799966133917068751158049600843884521691898336541774435115545423076510187041895261808008906214482580720556341146268217717741661095650515235200689207376829425802512586075407420077440992720431935254325957255191682416036550289616378105118485249221720967017785710839741225058862785716984080072530587435849058499119369566891340131287749928810729961276913163265996570992821530236507712087186528328754805413057533558261526556664161127563276091383432038840718014699743603061189264251990505632890157086559390587268056741158297693559864921750671148336266760295604656377398750275653603653981829263198904787799884920912383882035316197448160795222415249451686670987741612743655846905545333899887721022841447250582476286418865308276646205646996954369006254891279681406970527545971467295503467882847833189390445712727570345082049498689919546086290268293809121678959722708068033251458672990421694047051698476786025556472406696064831182605092797085393619964840307370269727493741326240267519640569400475520789251282696903782114482691598488894729365864693813661123153687825356300304634622233853201419323147369551770326276807466708410019762822938610925602449734879004952411599168541794865434105506429643268175300584610745031786706096256994937517719789048466074522025179884029486916575222496016132844568160414405897830670298905831059612315330336531085229122045785918747555862910671579240771723877153519287933474394482946738317242800939890937154139985332845939212621247162160100244711502741740884662096379587451635368840296871941319136832726593828116655364376703305978682919087735689724459917872748316512747008771780251302217731326824843110823237568542913361772456890747225474777606342282184442475068268837451577946859887014744370398928662159678706991604822398122818033942019612042530901781593206751753291098825050900346044088491503354183911002589905119333131246346764573373333233645561327555377569390975532762262122048548610679046824320842335306948049199756491374525067826591036126819003837774410249628195617196995196509882489355961019106632489140744693778365707411500531189993288259814535702714550316345114253741132223511549438719861468725914086984347992294385106563868183194820748006547388832211071697760896649979352790682995374398822985989016408663520726942648482289925427766958770770709979825898775414448719395329342061001878472353209343314142941753914721115910640895805595190810088066876067182570358995605763962082225784235904715360631174186028586900196354040992980405228407644605759002103075906898950885967757421423606836032890731259613169459192794056701299289293543508120369120465734715262702813604238430952032615811518244570952524653474503132727868134734220858942541495864024415548874418650733901154348805458221)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [309512757039433114537937410,25152079655011275426918013111945736,279293744052100872827849227,3774782550927058376104945362860490213232651958332736734698639544961552,618771989268334847270774545426947543012049803973129291789610142234,8337434315417625508461904529845642050266068721183128177217,1197918891975525119654703263668344974101172,170158709324451062379693569562927516356,658858449109192012627230972971320489036486,175304869889349600527141575,226654143617637150839737125432659167945,413466503827186209398770394,618757323114048968032507359394135014277048023711803737064812104412,4610661042741254166782012891628135324547568433510076493678295197731554,17525586564783575389440736481790743,2476146056419796701823042997055,261157199273657172350487363,297427631166020182354905990,658858448865713960864436326133681142156168,4152249793112711246306166147026684051434516298368344024792790012152733,157526824236986974971403499893198572500,2535562346143667053300809354201,1822462939316628268801447447518,3367337156567640561909209123807,222466851039882090302950368,47609561275497277696076164230332952370159037187432839190825962,231611788749523068841820644233153750502657222763824628348663334946280810630127,47609561275497277696076164230332863233640210213717938778295288,1938474340153017067908659910103793077472250,13783151039621640028947652952525287775267343359]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 113635382419032052057571111598653626960482618102471346905150208706289256572889751824336778860016750094280960619280890685421268017529332108980499904457913502616899182763922847527431709358524524405012227119793444517762729104782560628647320205480014229344844179978554703007959281714886236149744017309725076400903702916149901841618217442128801652218763090038578755623310572709403265806026537842732380219149264803162276340528598683979797249777742384830245245975440427916574941024788689280143055103139251870088736456774055152798959062221058594988988228071886568902863909861189860226437603264446991922080105354654902216142798296739539211936118251549621460329000487616300543660532860356316361010148945432078681660019276281447708636270784530466388479799266033098070856914464866018498116827830180284095381653958283744271559497904464970485067875846835892716139423960202855411886865313258919569904666963262944652318900695698480813005355610601253835322002576269119695178699329443204177344747040690026359802492528337287107611200081691841029265275398142828581993172881198988815030505633878063194649234185232735347961138573071456424464462942048262225629731270443509832468185258756356235412291505933909727779601909716187876798088244918427416224304025675809323511078614469267457858074315452774015081261530849380107467579887979535295179481440105565059821940082792982301008831832418116213477078771518675125259068056414500014168906226822010620868062672079171532974621015348394745587568382431234328189665085621697898002979354010254111204433062260388215905069198461761341201855313568991756545219330345470147290397582302782605252008805332599991777900342009043741860214326750340146295389891500891876522940139795098787142378231477318119001552505053945963736231242814804730801458954472808661041725169815062364322723957493957587330572164548753565653436689579039723019050097420088007399807773507561503408183618962864992996702851532496636909572187029080094346149866758998357654766014298798824040974654505051635331280725204058126299534650320412097889618236155034278221681392604401943441971395882900790960739836943325186972701775922880601790426434178795047551132504168922602879426018058044408778652424473849714675288553372841456924814605955923221658714677806360829336978024083740811527514876661356128050026268883467688044195187137666837483437857181306407674178793910201843341686593193851873565890203093140176108631304788206916223739306234656595886663791107676981592750365194468922788828072558540347002165351186042960143580842393381618185296898005625122912590386854179409879851780488949526859808812838331202222708271515693549518068864644253745123172183572001745393223160530747787338521348154265110955734986108942445738747377679234496281257214577931450662302666470952770395645937624453999921428072246791403178026173276839963145796337979890512516258819541297577774388464112255078226735234462716645242010533711656867486405574007268)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2179001770810963784704763776145,297422907826676220648246437,1361275699802376316936865365077314832846024,6277811192132021542267856539437197852014151460462605257968,993826598833615894277292633919304430684084506009423097,3783299521304672368298976595197,1247978974936118802029176048899,226643759073511432396268382818698677564,10571446224071862673114023179819252863845813631,10571446224071862861300253882898373170667736463,2297839179469053205634442612112,2535528505667036265609921056188,164426604124689724598930887,2198811229291097038572196089288,309521021252756572595965432,15165900693756800986149084902777817961585069562,47609561275497278588182197416644916554854827334484123634650623]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 392284483508203602491418172843961128502128339961767062027147275152024083091260578073736543653842070803819543698479676517259054964840542873345229008970917003901985092106573111538721961317625307083648911358717674676251109129834099865422872972310916002932151779814891733722943464951395567395776725274706411879326249897110361827300206284423646598912929559005938023398811304166017574901290570964286914810983757213276670756509426208111152524733414869051962490287084864470822818828093004845623739089292163125091912046132855062631617894349294158071892426843775136106186028075070752431455760137902996605787415712989844139735549417372728166906753079064978172096210032770706988314457907608019268866781381859170461185790877346291957994969906973947995398743970856534958297607692731843178386858236112953564764110444638599161556950395462766723630541286035546438612735484182380218058330468672934105899422345820214126456428553149974723028489654945213645462641710381659167012221353906266069515861479761391886732933515980362142312422784035312559277430061276252770717698493848982531727758232353812657960045054522485817932403149843471046242819125090896752028577075936786613548208447300636990927136326827776969069864251306507098945981273728167019668016163087362255857731977955418774966827447877781181025309588871879594614879835015311075663797564662753276212587676044796395355548786058882457171758599737271996868472338354612349758269255337178439843519894764928963357636537649116403069543709722676608506095725821219543347363119184984806494055237326721314475062571636457540017878712138177359373415758049260630195148072627432589110761598647574622487249872938200201837973326990156198570563565289046352810058958944815290043547236829455212069314039137767417891738429349538355779747843874474659444537872880278041482463700436035717609786787853905331201779903488268989821594044292523187361568887315955484265520521888270245901108426354129287565787601302035413347437126990103820772791847755282107298409346094040868543761844764870050119253347604466527926591115404980746076377585976513609691674691169053908334346927239829176670253398342497063854593006552221374613535992608696982293323598567737701745235262219987787536725078497893446720278770153520215298697665185268862960729044261940933650569536311454612669029009676211021422089893367587162209524928137404765300323939036620284647429049677161787854343982741509158105606873354325491073799841516840995299241954492493619269324863428865775222598012311969754343269126291347929174444735435308546136583981933371474078812474316724728448472254473958855289815148196533001117513802350015516539764453006941524292725366986243172441457498608985646562845457639175250350747717454972462423923710429932471404992009572076215091649103219755444331539152393841718019651446841146233711436439031453125851974331732941917929291794478185707426283181752703821237149550403449)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1290459744149397298964114157646596107161189,1851293599628629847654468498908199814581902,286533720166389421681561231,25151049593384300097446884882042637,42387651298888115201755686329662475832165038608144,1361292980740154436856518908881986309115681,6228813249965695340391748549234197830324765570768950939430,3377206820907361338047855218559,631628548027845799785976246170498867285890,1366656405560674075246186033332935849627533,766336930418576996254553654772418125700423888847654809,222460652141129844488425370,309521021829358071516581787,2535596206102581858116599205789,10385792160307066378863977521893284,3723869935315049428403235835817,2545513033752195352572449345472,10571446224071862673114023179657123280750268375,7847215342622820054804520783701611108261399958786474135513,10884021465473444963238245604557843189440860129,222466555171220651468804066,5983557070816991514359978624335616994634186681319535988715,26173902732015875403396186829996488994919545892954121560533933852598095871]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 52050751636390632764948837148407856026540134052303115455425187010274653072174870180692177464944031774653169812303651678399450526389197793918912459582360687518640912893060072843321324695600569761333649610339443272111709079488799773784726879741312849962737423992301896017619050224470832821319927166798399176546860648916601878102669842256678249841133522558016820086390564280813614012741102906337567983304147148133477200383409283134029078002058619896964549258254811945780794510066321161837553372468380709331876163135048980408810166500899460981805974484820687063524274210477046007448010801968660821481509785114240319145019167562171009498426368884196092902621461229859258565179061679774626177367062998385179600536024944029630794176210664895930785805671135848463595580835865757516696224073782223418613320556333709102114421931814041405163453043762439298441580817451654758257796349224002196805938177989867044973378074350247792164530547019373585692675181020701143833176440098111263687643922382837881697010557284127008266310145777203712208834402935668082253888345976931706793850710196494574449833365472162425072393870262030532216107067418973863408647510553268482743131887623513574864557571595518314429304560098623651833372897789840206902708670662304903976365335506905055598991207253895243874101827094936219584695902574531832180296181906116100641441550172202040481148455842215519759767559794510574150103675754653918427391318735978420538311983494342958085437902277040339360886187878300364466902914617663217004887455516787670109519012451861256746264924533247251711476465927102812858099297754309940606897414498549778721341359475456598053382946166577182954727024530203087988320813984875035772107250257832184254403769989898057982614914669965561570375753621646633967986174391229102730311497806834957869063865289559288860720338607336272254259810509164954614614340463767005597380071491177406072379179885166565845093970678285488621403906700752171759639250862464568593551825050585752289432387279930180673086966535916308433092737818781364011410840188215049818015526361942538403132974831481339990121894376898115152883832189120696683782646365450509484882120479225086990364207967172795921593172595346138046442971289447760832157937236695384314694278571964784744899156015019482849040395356616964306678634604160210192382983439510637147416393828247476109164061758073637066508063789237858692522957771958196242147907825907528765871941049124236108315684039915604417165864435890350828963946925542886933189916070526816261115974409451864851371279241391003315934818332016360340057780933132302674950352721113986754883115192659330855941610889520385429118413104364677401447234647194321295429996460602212019784760253115075389830509249689500356623756842187082449990097158388972355113568283416088936024046305020919479846512727156412991313663633714795733848636096007795366612493833973558253458958666182494485)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [222468621566915249094479975,302259201581102276361801930,309521022045381309847851212,309503310144506451200987484,59179425048991498457453,166171349855642718747077261668211642737,15165900693756800986149085640647580909967135161,1290459744149397298964114157672988681327071,1290459744149397298964114157664192588304892,122299036875885160321346036276206031359]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 13170577198749829529214303729037272374917154431872845120835144329350969413040575843293174009619460488097822815894788505630924516018580350456431762653211145473543936462763365222738002294731296570246816780614595152486922363460925837469656442585613300957827558163359548183488815174526177859414647146897219425370654548495276029284991697056833734771365540588381503129734439448850196405655202643015269767175738825848220630930364738619379715224663219387952000117623907895827088127930002370391372535205756146898352344249874872731852315175587461260159735447222293563630173875467550534655934241216863482895016661125960416063300823645028141674874536798285082995617947634598971477577357192430708015571756864209671965289306012588484720034131055539166151706491962009003933075910014084764969982223975554117915016536819656025972754947734775832683124176205152430741824059285022845033699230704275704233986402228628152699946056293101505355827243317624209454862304875073417905937049819669663073441392308120073623913307486576953200331246210811738013245934026156395616013012345178522189520085204463037254993362778088944770473742985230088351224507286228315540039703237426709765337870557126959000516141168555124739496905183755340666018072315101706283333116465756147247827315581862267996493728544375384868155671448108252213501140932993844927909589299291221482775668185464592664376045866980556117768470498869177937345087211999734354429571698712220396814811045114982611208945601081981161660901205047473787815456625260817995996598490818271691409306409882354506277894508755947754757954275820769224908216253724113367548525196848937439796643489505584122822586981228899714890269513973566786371066626342219719298476021780633289469990821004407664362919800174377307313237975193086805055447320819126904864622746823449834584445296639956373550581898465909682317516699137530291830422549167673450180916164348452310459760656192624270808871162942355091164223738143795284785452449796876839098103201779586577879246617662534539080099781246897537097347390776062907748332565356827521184606525464175777715568304475540253261233155911236153042885718233528930755285815014905299851135268704088309720194507938054683784561879310306938255900430864868951183841423167973054799548106712535776677211174689836682308140438288648705064903331993520668761790711667897496490395824538222898658866535907791184915909921959592981178295086121332997847009338004526936358317481328186521350784086846143748934113020348468022189761737210030552913690036965890462784218799542641885705736705984878806950894209152595685834830766882695168405048970109990632005169108667148858744241667939602611962007851997900646887176966278545094112505693652005766100235037544310312321655905093136874344493721816025154122037265755281513800955997349842955634066284861160691128231729429928681203869461226018373376)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [157526824236986974971205341509594272262,19960030464284773226255316719292937,19797949462913132638095028219302412,20609404303383342395664284370326035,152341183373805277363196436,297427631382190764369629717,1128509460162402029659407537989890330717951133055865373,157526824236986974970971110348505895454,297431761831516819572937248,1393940146785556508817078775978911127589414,31879504854181009314345,670710146552362,2297896008132646590911375233579,2535528505667036074289529115180,10571446224069996404178827430330804138896839213,3723869935315049448202766668334,12397509197177315578418,20284846164660239535033371198181939,163512569563420862270546472254109962805,17710387678580137284322,1290435815773615498183641591272052254987137,157526824236986974970971138935808218086,157526824236986977775398671089597830128,3774782550927058376108233786260320651942952468559503798536417061786613,211884833871895618910813006782567994632310464729510733658957706327515116438856688810480639]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 46386883974230578551945680996850424358720557391673431169890434100933797657582722019636245854167369889918558799076273460621543665144471623113074762313670850755732249983095695515172008871751355007135786429033684521182355396219447810234076833656296732910618377265289681474575893876043180625400241333559648276371466372472196890313751352025695495331249475400455784156916455502509732511346461402725720808315404082024123830320642287250356383927209775019756183186786398392519205009984637324541689334785832700247960199187677267114431703349233518732049696945835704796399026616001519320337386405331102914187836810962199655868418675991687937488736990308924969249839396609336149090702887570129800863245263317151195347426712857628158490770847562527781297392358942802019165272872652804031837900715333481512331668391422519934583771936891990596614376449183320420996215221672279448898950920201762530556662851221660854167276272710079977157652052418334400370471709481483272781857440676806778992080317459778582656247052838935562753772800600007600323209984583945503372014611672788963823149486094539076837949183698685146838754772150813298433904865336803359114032905990014293859268485588636124953085754665523283552794307960662387225546527554909239386352954787302907833075365736265046762810481419230508496286257259310667580402588201030634408858272992552097727459858546013687730970503277361336531079870317463703416854655903100814797754892896717344463002339513132860888521454078502990305113425401978102485504931278234866501111411955673155829686155469251301847267867067365418731419935527265416563880892859538074605742597154066458231798881967354440178373024593821734055449508303856024725966223532283054021240026457099029729338057174126084438383467509498179341790701315347588732447487972193921060173305169498539990485960317358796351766474592371713306815352930921233095739841837059761303074032408290473823828171581210371663819519721789034338644959985374796789314448237362009531877900771768005613624605604056675210857409759557066158412371220866316185583413070463660155657764685259963797111015913123577855242849956446352620645527391349769285311578188198493907484392326276579479419551371835430082687439202419405970663564930582125843629353183649007995395783138540358783959950527777825376937245239872965914941834752553676756135635526739072511547586051147492252247362649879075017376206755375286121791738965693758583431153812066689766534026833098590059695454640214635829300546974738041406038192086439680188723766106109395403502511751005018986527075528995054233906853215073679654074093404075702521309673138079289161405350370048253186125389485193547711862782267212913807011346715110164489265795326803921970385545907038240334088156875815895071031345797894962674721101791378606094084257269075639662830189225104978859834458643199137111841447555217593478441486786088)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [19229348661741574093136119720727705,157531448774959635411888028212232344730,11776083924568318188179940720267432973325096091,21252378744308864079008,17710423707376619377825,37782246776188785284258,32762966897912428909731,21252378753104957232292,27155841325824199054501,454574557099129827499988134,227304325205736502773568679,413484656017843092335613096,261148048643691121528820905,302259201400945096052855978,309508622806799682773603499,149916247410133628498105516,302263924686373405579433133,227304325205736499551949998,2535499482000902948804856403119,297431761831569602573522096,309521315175594685394343089,297417890312371743125820594,295010367804962257611543731,309512165590538525651260596,309521905543462638138053813,2684330103383282871,309517478973484664760227000,411049685205625083615925433,454574999820961199659209914,227304324845382561886459067,215201488548504149936592060,2545458626037546579953897395389,3050406367014830200564765840574,3763492480381408751883483239615,14929438206850606405969058272269504,2773090875319447709643302393025,1267801731895307613629821113538,3723878398533602470356085134531,3763604910924976465591325840580,3070322223512064488612241298629,2198842660623564359710756721862,3050507925786769825484184900807,3387150241382492778688722818248,3367464096582677212973700371657,154205376988860289246282404026846991562,3367452008062711170393726145739,3070322223512118582387451679948,25070326071842998660240619355133133,10385811996361914633713874610312398,30911660032858976517959488876729551,10385831804612797184986214895867088,10385811996363685593209149619590353,10385831800984691560569015720629458,27586226269962689948637972740592851,10385831782852132377862097473787092,27666444769999501867644804946351317,166171512392256818178519709904724710617,1677017850620774918936840811014842334467291,85080734143412217483360249268320097500,85080409486188720408872137418126152925,80427056776024415013560139935677830366,252582202618211347725894808745542833375,18466307521343941901315695257755319624887063776,62480856071776939824895220023915402465,236630168356864220158076485660740048098,81092481971254935984397990439313691875,1137485635523869482433842941562817720170995720863503588,1862195270825495546350219243680998410114277,2047276970872992794462080428949388935320808,8251929142703912956363930699556066895032112361,51628696385842949427178065872452432069272714444831787724723434,9277850542099568556309740417577416017901671659,769333742024239127397485897203254188401755143867225324,8337443291960682054779260546855089463997822114739210048749,37782318835974060823794,14168720933606359192820,411048357040051771159663864,105189091083351336613106965,862025169786134,870821262808343,4100156549409553922287173489944,60212442717119233348889,4139818997736120915357194605850,4238854200878951337349124543771,114095871260,112484799773,115169613086,115170202911,4248709354123799555275068396833,116243092771,855428100019492,57408537617915381503270,105503970599,105505543464,881816379086122,60358935634250901378348,18301332060061741897009,10571446231384644890901099120785189256519636275,21252270609532316177717,372361697308260779380495671,20771366359733183219236504431646008,284125609596917604678522170,374779844185476006260036924,413466946621105970512450877,1267801729386442289227089204543,170159033862775497939502116615264032064,1267801729533547834463727801666,15253956736326385246256665839162694,2178989671221185655926212678984,9220202611596121907708618950957303735263755615418591270218,33588938105377438162141992201114956,390017525968885678816559872116655494004553079049262182314757739857,2069150763079607727253942176928120731227477,9220421154325229633909084579750112617091863441476042773847,295005056547734931952260441,1242249362158348048608959474577486062730125435913000283,2069153403848387370242970064074004170429789,102284252510,3377206820907235230660681815400,67133072907567808926431998417259746666,892999968022785474852291070345798497490292,15210311607418870057258493548034022730703459704,17850659805050886201237169234138489,1176138159196768888367627216917331720426878,30831451426673728890435802764301698,2178967920002318466647067612569,252563705030902358955804417944690939292,709437746934557615503520444965177660675785401496917495,9317956058026252176333543980923068377619528614120499598847]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 49583773774258130321362430562885816267214186147040259083406956714949004110410478224873432434265375348094103163589643827981220486950814026222660135950729577212459358944741736334635558189464167934818703430571743146216797945838402633822370391021273085584981834870609994767657186327026316919623808591006918559561955715554065385918718109351877548672612780096794354271705001107770058477273304737679028408331009746221650750202421425860924214250244907267875500463161671796917199373071156884138800942970809710950178912160537416054318832572094349460581480487508354676652554488033719018510958636043905642122219842188184632323710209681278707237099034790173628448669316376155807056340283405613025392366381396056936044392121770706918108093648634170702086811420925676943028842831455081540042133885495911098347389435649136190395007617206318760376820461103813281174375010957974824393945113383077196741184400198895207812031173658297163829680105727384107431993667245488156909917704625269774436878498303098120299127517721932465477595826022304343810021426826633158965607581036963156118329313255377499862638951789974635337969538801549596986645535448395910038441200836875016885740222608402044381430287173903847075834770464421789552918640000754291542003408259119179451739432278363698176525160747039079204757961457612515526733052030423860294540807788665319920280682416292526678270494429043135970794203991077331922330166619304712616387570359561101921499869591245323676083867770882838476705953814854288044605336301561024903045399415885604151186044392678549239970483777223636028376702201705652909387441888321362549060865455401697589573281527807002694197995964465503262897669640423606326976959958745275115989488721570105666099696794265101520613763022530123812524516291828480087974668298216565427179103582817077221065409430839126051835691956524672814808791983030331532581278569458124130741740940719342644907327559326810506743550794942797208193168135813086640185567956331404721353641275759501073047829403673006741184174049810752165538096359917428252020702786844176409944593579209023907006620198305314429798552591663634340631422459652334531243808827403796209397625519036805658748427556132113227991310060725749606180147183355221654215768482968805108645018927930168954735834310899741293862604154257894431021486523717261464090606792091269017831939965469830798419432039732236215713249842572712726723281311509319503704637864413255441492871382863685596498817982514540512515303283539317250759592909968206866554897382459120238119324623038221329216530969849863697506420594487839449038225116792988460243834634852530202816616396166810517499051300085323005949172692421469273799273347980560261345454076032795635808727751706355176194016578204122676774285410441870362436632005219615713616153813953712789655410734970128134591940536771225414677336609887067117938631210784775415931958171863350280168724598158746417978525996757631214463649186624491823183384367007472739255911609449330251950258518437825403734364523191504117738868056593201287167455069102882404146761403793432595074282474634335838802710901655336633276734525350415459758105943324795219918855276798769496070255509856375141054647917162412284010894828463574870213674522193243843774431509321046374736601422606560631007202305232158734875977520333722922520252)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [85080734083975371739776791541396952612,116070161852074501606364711,17524952740694158306053660538197589,3525804362961725544479736354408,252582202618211347725948871730133096041,83084944790784984653429940095030417069,4522141853204436668,22717170354138705659981423488685848,6646253694387002422862218475090817244656883484,3070233958939589835101693499166,2281338068571817725767095456774943398319903,1393958758573992585181432435810809997448993,2178967917935382410466123732770,981848502945294473942712152441031682469870866385884964,1238057318077922088644640560938,4288364540335078647493602989867,3367348039703832116382893659959,16949263332256889444525276328842952488480823098,116925840587077580914007675220088309083344738768705,10571751101121644495646677812801742615459026756,85080734133505067882644987583461119828,3763492480381300665494036961123,1290459744149407202484723606654556945930104,102316533487712130729930030256797611647954234005372,1020713114463151649679745825178218101765048812877797257,2535596196067048590888668551052,10495451449239955840947068998128452792138771090729025034128,2535528505667036074293287344019,2535494646445198453875097884568,11419250267186086667731736385793298823839635357,1393940143621213368660357625334046927902622,2535523666421820624036158658463,30505942512520507732440383404955552,309508622806808479403759521,25152079623574186044083458152388514,10571446224071943802765738184270131203475920839,10571446224071943802765738184486350165078071294,2535528502124540636196915927039]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2688302759561275226866514495421079516899979384735595235634392487126568518796823766780326571028124648049863275557460143011721401866945994996790573807938422296912945545299441836452210625277208193687226465702323692308008257503289242434554628875547151959235109681566017673117450297326943777054243083652029158720412887615728160526777477772221751263397149272954728152131424335936868725775201607121018005226386314177601825915191529570226311095325384615154809033671175721050860732553508884454539097316875323004638916023634697959197343119879393581723855959435610758590211308265104699797965256748094970228659338168063242667142795244068595135633150773598521536370694406589676644136981849770871925459334067097798016662404792885737829572838208020798856954767769848432650319741067425087401314185928739327223143306464826992401059331077901829069841509773397113220105299157013891028323124968200140493035998261711169425048964431981336246809214645952160039864528869133557260848411731687301711784226830432025541087081821411525760600666730194983153918873549783004985861966278384851620587711359509156024517035338736482305892759982912706235973242530064282621952454905615990353621885971536748997705397079256998120980252969911716218275665872491496318588664513635272865094234604844203600197964151684846869934486963261152251479117944169198306604288580789040183615380975250399890857478270123985019827045518169602438329813504605922239446227218831853966414922927716281209709396649149005283974567849218538186431117086041319945386860281936396267057244310449522078235536770061277099907981668119206983881119633819030294199337592634246430966076332967767044150154059462164569215700531456052496965496989198022995515015411381254678758370166148437497871464608754364960303595062514654611461533536812649839515063692683631910585732085689685209436982175262301991590927984232098058933006377816083479872080102973327874319662854437374184370366586057797445973988230851352876236572381065316017353369746587623636517348921476100877550624486990479607150276675092284086309415834446053291401317937723338930924782996221350329214015856503651121222262813856063429889560040145228086997281734687205246746882909183720039137776726698994019229774057122024245127110850039835917049161858808811360148874457806397344603078483839899484017487605537799126845389908627753845474174474040539277371688181466638836876347218022761393996785271555002153951509563955937686206120712383441414941890350744913695240182306831890582589164668017464099871306701413895553498299780789009546147662799531174744481264677011288953942184455874501672161407439213610483925019186976999304962097999378395028350821032962806871537888344906006855400283375029516072660569787241477203785168817723421953109473641843180281367833988093532833800928275703958226618360318624808891982591700559620727493872052841159204218138288182219075524656950412192570973410640490931180779332221744884263994374766186291688703595171456035349068899773640084)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [113277795898372968583556878438060402827587872413728,18466307484127505368394059010691674514303899681,1290459744149407202486052024447035352438857,1676988606712441628226668244671856443545676,1238086328312591690274609977422,16816052376652675788842052105579340873444513871,6277580694689400952168912952771882825763432486860017686615,62275715148286364007972617485872210717209116592224591055312990,113271640424410478407838523275416521471926521583714,116070899361494499922040931,284130332990419110048716900,3525793483219698919147957246054,1393958758249127373248286516759844243658857,309512166311066083760953450,2476175089826243092169099008108,1881891325679031752499974789229,3367337157157936372267916515457,631625224633317973170460694487459376158889,77102282648157994561976102751235102959,7699820377753028150808113619948598535960342760477403535601,769300853999631396373956900452378515747969329397553411,309502719848696093569079587,2281399217846599316945938138050786780666173,61872926477862601334397213588127107569223314557905033044318537,83084944790788612906394100706583566741,1290459744149407202484723606643561829652970,10571446224071943990938668784746021527179123197,33670067738959441122821997867620863]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 464908995519706469001014900251515993734979682894177897968332219916882503885342503004140870117242491356797831842233025366966071031100412372180181693881483741578892544795912662332095439575629314988885013717910012342114274602512556664282489512175167678775758819078418363103828554923523262947628158190486917802385384823750471425300773050956473630444405721326329992126278546983338268990858676816976350146729390631223629795472020711094824898242232503708062742842188962584545491862702742831293375736909298786828802625078023699758459991098312598348250612020377890427096626357038288080535843279439756054658434705411938881656631420220365089642970072254611742509754610002222446133092574354051045023769764711245623277170654306942175738491632282154639452011839143367479046117784261194792312313044172124255590440174935029107300229776127025350157949288603564466194023425330985926959264265027074971294403172977553816626607877733388030949214509816995916532101294494639359889099003713283652745657815810983095654551860018047404083830923336870517629594824911495740357794136238854464557545971791848919602741573039417411610073498720918430966179200705455804099433246347298977004260313462879393515207373962249460608414131531066975968917105522330805241572116676490754461670263248448019261078544713202416617962501339661856173296096402672884276311366851839038202952607548207838246958798579228852246932104565487552729645924924873674435523969700845323783792869613288951674957317611041340392378127614180341281992090089798866958038933073928721140361007537989721957259550580842447013664942152256181446926984173725506553785092229775558388445379553238405523337345089915402758389505703534538692300779510592596306001699096625605759071052650832274467812715439994585495483226367830231103609309448297119132930978833865594489415618102582498798383961018259226659795426282564217361723992953773078891322657717994827384800094815324889012127862006128190379809664815932141795560517097899535048265617627860262062215650262054082242426190240367594058914391909223035461811009503378072474111220846118938354235256406052073974863697052176934868924200834224724502560725285462697206599088495153748992062415678475964957715767632563738309579039577922010177789009127603125310832232422695684453311011271146145354689880042553398596588913383670720682685245863023592744118655081485305561069358648479666324313756732191434009734695865380473968535369617872450280636914442676138917762465297562056381264347409403899905815059374432634236989443016003512678912380010010033821483366871143896156098931042379563800486002483841264677958832926276795548879639486457349517194049935934644207034011451520205732575142615997519990516452918223081859711867709065007641392016149375475044631635742366648162281488454597273205091020616499636883752767170540347126880815011957243881569660004273068840993476622926590827042933715068441754241193916446761393586550412154)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1020712748953812607229567460150998492301813704987269771,231610352107740252661766880803903612224754897316459047187827363767876611529402,157526824236988183897060987134811200251,309517478252853749068028700,29221804551707462163230,401550722822868670716583786164483916231624324466263883982545247011,1399403276607303832397080258379456782326593,265981390919109371695750020,10571446224071943990938669227467863903045573544,709437746934557602874961950030263495979921997109550015,30911660032862518527024222683061201,86601287467597363632197503665803811541198157274099,21252198551937204509694,58465819766142497959544530374683169229596359547903]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 85664006265869648048347500098648541123581580574721499045374016143768317383240582042376427923939845977076367910963256426270954281234676021624097239920605427268365313652425423517205072014474806310886938185641876761871973053113199461948887080377297505623029103881028304087474586446070587522743801563279813956469906466101503448694736366106083966521213529536782695767961236306515303948317064224029441393999404045663528955460386550943002190936873847261797148837240449723046192960313308771150649467195436702247723241475781083850574274849219651059305423076497856861772696442508756289101267150008189833002230604729370356976393578490806148140931561336580599832863215577793905144733229032279200508721874542203218414802130627434319942406256636256688777187822446994055495918387197152883257304640886788525693556793150488028370783865582941005085020467813538652586009662536180636769079967629081211319261834710512863940873034096052703746133050166746036877607030721443870973637064653416626467574091766830125945278032424660058262422800326147350085345417087806517957491444111344273289752466436573605005472379373151969794252253046768524294657980633563909329217228936253999488576355091106040075636227903379900580169235621095878281504608774286521263181450820177452764971264359862096623305194310131605315268161005902320750171291067750918341224941584319380750087357142669691898087143604564589966982703908669605909140625275004308087914533079054594775540701387189330895944664397771617929510785124186264865392574315387739036811158421759944114552779145107355032363089012463874289566923447227688695537364683961198544924759377106443133208195528186844597855524393855435688538096957160631240753038992805034819061285705197764392373519011031037034616906749378707918536186753945348116954889331628676258359654329373712441358288120925428057526527409731213942261665192174177898645271743930314228337627334052327526024641338173081818167376240950039185062375684106635806414800325815595082455297859976324486281459077610869176077206548959486389992440385867854840551744239974971500406713681273394578042845937263588274060323621587194664383263976346136767482654420170824468989204305706450452413844773368864968695449725703577778156445035195584846513314252864971384816358627459478820659056604564082043919789654765719703553613770438966399559971429740437877722366692344813517116269419979890091239790809047884888448103424231503925638340133481852226977829436333418814140959423178075530184312194295859405402792369071057275219283846269836388988664767076732805418100485914896851815504679003686833484199890676800321742454205751537189023046834202562816430372446044405202175623648729759469885997905541952346995984627639503075472160389377291718388855978906557881479191954477907801497415600772250531952004649580628087204647023286687356685729011279191479869)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [170159196419199045224942597519960857603,79098477856964525947216376119673117720,17710603882151261396061,297427631382417263764954206,2535567196015630295672784575585,78926664152128505510487307311990633470035267050605,488424627460182234396613777,2535562352047057548636681297042,16949437556829239891407908331233542660706688152,309508623383330812412189849,2208715956316617501484236135578,1109322436390870646736185482470,2060125674902756558478847139073,157526824236988183896808739376190086463,20770425519265781628650039985069376,41967201400716819671872653470800208867861783381486365481047336470499188039,297427630301329053899775305,309502720425236021985828170,268414002007239020250029388,631625224633317973170461234941406235712847,374776154674522877107854679,488424627460173446358621528,102316533770800472852086703064675148936303837076826,151130043656596669495827803,85080733846266708632088552369308720476,506866831655919796960102949987231939922543366224055431982612110690,20771326787973775263238177400577380,421299389299825863125455672351099607009304679107149850834352528772,253227345304784873649711354735586598278,475117587944258078807612808,696981373615817339214514417382540073295241,47609561275495816194493277841913818470991460433278212164443538,204716121522546434678390567763966713237,2436527156283789456055804386711,9318282326212029563494391560876757729128811911886561762718,2535562352047057557431700577695,5575850607916304217486572216927853314126962082,10142046701404609017966463078522275,3065338324659775303557063950564861697495428197591500348842,28272748060026886311250839941882765163489792966443832021241704165575286187,2525684208844629566392649014700,5811714022887895986204839566274470291138728490607567592885,1808423679932349316657410245190805310396674841559755063892206456249152132709244378,210649694122764401992122458387312508928929145550213031063290797544,1043080295447568377429357901533005887234594399619521794825937302710852156138180281754335206911]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 216800144120179757960721678928407968238180427133120020850260160237694815771141396987892766930914971386523917895241598555509935642598843945833979872619069416998185876203521720848264485529055859192143230413938339622572232799570830501487109457486588052881707107651262874462173785684957269360934840645328834615657245216614020802156276224578237860741399396156954438080440759912807963591686568490417737623422850200114002874919076678765414736079055030225911030091084606721925678207308307880176510647139861865901597440121181578260786577973759940655275586197865946805901302570716931347289615257224390711417646539767687977454378987261261630228566312702344373256720057276025268669286395674453717872445281675282909717903197026103912233074979345968710176430668855990744414278137529780364902642355117051865905378663951386695904162029470730122503180567187162285078552597367930017252087435532068964490703754874374924988007168611817797962121188495183318051944355013207103410385279424625243853538344898113093907488599294975148680211105052348010834465764922277553654769297436725732097696521144066275235863156698804247862051855250028840124672585327774138884280081544397139120159260999023979929930605792872063735928627206922846877401886668470536911072713465023420896956802260390123049155585993527144407429798386080571860812666950242288182458890989462103170376650705593481973410681400074075739216171882978924035136259076185993788835281219891272174118545865093904229138167105931872555803280046588356342201416972321570635155521404498252749900908110546630657580819884665746388167810617078178268148669127112538117266292030314633819267335855526230955963128619644262461158537023479577807789695158095882757658410645662553762219840892093883724303862131351843531861282658333395390915030432725918221452385278377134321111536081653185390128846505065850967035709656220725487418195272713599794474279441520320027159994840106291749767733197091572314950887301325639052139668377654659830212507146266663768372271566508163555885176819177152680902045837646017670484378369649962702764070144835555534074805999458460880524285365850107000177132338552714486873430718715870721424258117807006461940000398415381610023736716897343566502815570721028753913749859974830342807255295411029654950967600163067412819857532094707457986170234039922672823627474404440814596359929621617976146743705289298662659127307786426971450072392582506485345525244344808008966871756006178725112230904894860146438762462919225827732107176200617214633020457339577977416614314840663711388412765165046181726239395960430754356571440639935771376746090827229158196828457195906308586776942239791611596460574566548163387139873390623085317278901708614773114355087308353159611367195974193561597796173953734043534835460198023128239439019158259820495155667675608080954010582247120530746804452303992772153932655468488572867838362408200240693972877768203663504611594489743393423666580824238435108949132130)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [20852733814431123336610202263772790,14184961830556341838473544817621763528002854605,227296503047535763047472951,3195023574946577728936041401915321257250660280978979296087217361542975,10571446224071538154574873781515329713281490778,766334374039771218223435800861719795388754263622442843,116066324010511269089304412,5174295620926242056840973401570233812857282409,921985392043817326920664259394729994393181223484284779,86601287467594040562158508057186136087483556618144,4697616044112806283223852556518356461634280859780569076944425315150514397583784007385994045853965525958942701,422942280792825448650021567752557613894803384029486894098741518335]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 23476501724390419119249446264567120484345936264351968609248891728240318815670833376826842403141809172080257911704953865693107061930751158389034533663465450532789297299860568668355618104856013692288616822761639646713040692825529258090618221054903218627781865151151317701255222363729726414323029264029857408316160228370901923104204245398212770556771855826241371051893928940532771409696420019417749286693295707208854735452549876781957102288028039939729136995359935273887544020345563337864883248288294478831437990997527148815571497006087229960413514558163566097653874212512416702423922640393788689347078228441187299249072045302497219435572567006754405171203658107638951162382894959323140962530695611625198413660587197008742647015693906605729029107636245413574772913854738758907069624526084781725372227191894018394034026648396351356041129848099385462293581554776362883605431380848660794330305594613217436780505079954133257376397142147041544166610141024653544309100715192878381870077693046369625705031836245019754081623964489279677814140705077880356498911676314271848677206433418762930037884724716143734573762387021455407618226951422143180391800748881264932492250906314163319126836934497320155635187624344226301090928639708545721783919416622967990357450413974417032369160865667362980924239516851356404503101151858114468230120861799594129537478449338311397843730333293405723516551391421541995196730856316411346574152651368268585021920531745449821934146201906867346444697256478220081708825769955983025846816694007334421672533410748763942314740833462114114426170961880897332102905225976391709899189047363816147198246407093876384073710411037541653329754588210712824550600801510893428065639314925865165823854256719426320045664658492485719337505591775145542115779804841053216775163818432812545697807176908205434775232058628175063598595311705411342867947132443475001611691278164957459456254923232736722418776482624706044117755277836878854971950920115032646761765286857442726228658430602715051228404327364910106084253986589482234853197804265402152583481302297387871754504870378753188259240466793712077916452650460355566353771100349691470873552319856137339923103517334843087688089029166209567566362953791472492286492846976379591283479197419528102990661470539901765390949428496173372454018200588698877831474606084288116349117983893420218756032461710493959374055453554948839859241494755216451175587366535305491754458135734230564316031393748143209106311796335755705427183817517403038866522416844074394863159231262481222124064125003950566776783885093503662222807170468871752988072162067131111496757776242950687675495930983301571281402791203166115537794726861416686460606849407996398820869098026621391438588638158987435607704747167188877078949845056752918443979839608255887635194184300)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [46773628130848641391135878197470403110623104360673,1290506932960439827705740370158525942227171,1290459744149357684882857025477799335223613,10571446224071538154562784523319227406294606178,1263250448292396831235696778486712556609894,19960030369972029680510328852210031,20771009875323717629356673586323824,11419272001391828406151170612621482875157373323,6302331101787469559518580108301983887486932490243575538175]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 985734277157830275181239186931453010403217628991697319930998847044617942793476359164492343804203557356457687234175152850571802563092166771786266756019945183403617846783849939660409174434411306570329364215079980868270135563711484642970638275321760183605774732722142641205226157570313326614336515919264288027136526855881138339647922721697874271739439993169260885090466701637901524967598164306111542850934928319564691847126710105810740469299190117262218666710618739850834350013495994552098516409583492021910326592805782598886574070530143762005694022574434642924084181397803769525830020145779443518255877252162747552178619661532844279114548783297755582852268203537002585475885148515260618347458496600259290888786202094525564543973401173739239977603721179644686786038069785408487341619001468298054175840801805258448028198435809103778026604726794080642518414567309219953041264372989551390692672843595234314917243812457069009087723652533410923715818544218988148614917909112078226364719311873759143960304357935924667777130687846588560770008236658696393220085659745129919598025494825986357367857165619601217196461241216151111972100139178137716327214432117625786691170107632246855001423793455364546697005222501079926264639271440256452243243976842264155569429655281969574633991616290235046235976537389886387500754667715068402442880473915636579653537977097266700943777326394689173021605867433290215314669196695315467784605861236509918073126373260827398351628086985317412792646860246966023183976136921584392727139939598027980332830501822514707174439667151695171616456420719256779059663527342787244453067779800818534147551262373331236134260649235186263723221867799371645446048129248479714212258256698323769025933402790332191375366433257849923518704069004368656232330104928854792329840255406832163376618836609838468468586211895572850776361945174727627380902280135916767236249102160755101779124306199418350369307829004804001242774530966919384366260087350348669528736569723667200398854125340751085283718422874222037690587755122360269702412066749646914625142617678244172019149567260872754782867732146808141280929849316323140492495147717044332481185423687148903666973494366806052453603420216836356164225411677054005787187478937530751004310034926773296041535502956450565260147509401097256940740802113275762696858551922786808434301434568001399303338439159831561783611433990179870859402781104054760824819219174793040423469160586600694434040287561785479792363244307809906752384066784746862320080949819401323203261441677136793217320122391272996264870912652523007342820500844007327398412286775348479162157387307394593261164388048167560343948221635088044107811354654680513871495113923931290742254978142000250007415287193003898075484549823164693144054988659023697381530278264168)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [157526824236982139267926882992895451873,157526824236982139267692651831807075047,10973257097421215943320454328436896210392867564,1290459744149357684884628291272821097521907,11463873491788889652434243820054190883076989843,1290459744149357684883594967359918701437859,269892679687108405142395024550202989523151483202872338338467439531,10571446224071538154574874519385116855214433246,4697636209473300008580573170406059791947775244672105245673952378630340946813858737576051742197977928713430015]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 31771590536362840645819775259442356402508275977381095913266010617583843773057460003341421677165737061565012724014791371782569697811256071798744748346169197967113935643606390623519593094622720717218155506055241209825906622780324877525461124688347677758154542498365089004269227517104873956703231529924722861806420524261568231571770140925510245915477026464023162572461183596384100194980869895348194304253353249613647751455317820618607322727147751433128655141117138549032459169128704307981214919020843746361221139608730356509604176921588186106189480844512785084121318167951514582470892201136971166696918798459646239195169362653739589682002340313362705275240556636424974312349743601345153035431331194693855848657374707071059924905889316323614258601646441312206935008191064237826818681332128603939271575149244249785457194892773315980677309941051871671777497577867653476339938458029929932740601986067174498702619827642611387953405215931472199890108699318031009952083063191905723121727794818990944235700399208252837005712147080463959135385224199174987873067276505864592116432804595319267092297986899631529129016759643200371511809451136977412027349579468540711068094167921739912063371809960051358392020989927960163685181918899295653828253125796206072495486392992400361073438772295605411155542539408033525657884098789723730893487856427440601609605852513443340329087340068703466483229364224848963474355199671657815762061386242845653575300212950088400591480566338001161950570466759863537903956692696824848802959736176277166216912896635980223744846691498883080275913595456680374196755307530048865004175087836364956487718443992813203619187119107783163286396785587534528496195545093462260482970139547490880717782594723219681362184313488932564763452940693174342334165051794955532059246769425129875680173851089904449184631574149613804316805450736762021169239731633918202959957407939950222605026304230586917241620027852164855014767169590343187380219458803888940034059953647633104964580816376162790208036798771642060207645719334211123723882170924686696563392480818135026832595242568455272213781874831140445044330213433759982789737251698356344495939242508827370799645802109555887482366182044300809839275333318040137291679036750215218692225690814663481449855256358297659507875025673072059701505942897004621981321157067483087608255502779540925809658837621246565062491352572362113446061756852137017843814373721726938531053358212367929508559138792714826295102293451001746965099119466564726406524216134364520059268656343533841325999199434575572481079764329655799860957776111513919238944706506838835847724711909119703364378645888373994620010465066828730393053411470250688849112822920616921855291879178570763924789743398992088756570567522627590540138350254061125339902446594307588512340969492943074367404)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [19229348661740983797325761015080230,86601287467599357474260505681665394450608157517107,47609561275498739197767944300697248193970228204626929691288925,709437746934573936429142062544204239649088117813437834,137391725355328946498338045583714230418599280698765,137391725355328946498338056464046805115242527122837,1399398619603135920930483209922949667513750,116070899361494499921814935,2179025949326311121231114691995,93912051644734582491169242265790138758421713675749,5811714022888029687226867162364228673268932000792858912251,170823648058745611437410416935755802108,8337545063625948538114719155014662618857136008552430331391]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 48049829974005569814889964433727990370785487759787747766791678871750963465288684710399265767689021311922628423027374445935687711074363113160446641525396502155389333035216003868972996498567637401719010890285878478551935332284822790289643614483941308356081309726143126577754782006441788151047946273039405178154592508115994798445842637946295693275478516881548766436549773444828426575615372759806657463024483111713403937516260142873636873918386991407532247809225971057835970479090805881056683408328753339075465931814896476132276273326818147730002147180933235035016131916104256252350869422319369797801532907008393850751624016115190312248990105715191123606765607991364925655203565173600796008075232796560161416791597189825519726231107056810721483800736354831936065618469940379105880492117112834172809362943904328906764334670681094659096605666867373733307470019506148265434216595862760507481735286486426693423703958109829401901075025855376895710776388314772157063626472747002951119334952646895197139335805764094605451069493647517416793636357396526351765053641936461956270444784096706511665299802339919423972058500514549798045505401684493800396509590696298827262149653018070466235692576849788682645084169850993067547519143199718256581779588757577622227176875242143523730013054240846755133296220723353208689385946474960031588007653305676097885812014759919351602313240245636835213626123249122889362939456740882125047496754022849963140931833421860409710254864670858011031385334241539691814100401296251704672277866400195088879430310562769867423686204328521807059873691702625368287914529620363834128968559272764257594623918501295995730776203776874001789497319995656062965112943350981907854604439412791149764288044775987997143634297598785192790672812900023336077288448814823803164357924040361297782373223445688462957042152044785518141600067106214142743432882282577136865102192286153500217816532276309432209197635710288864656246297228149883455800762300764593552953485564797035026584777264941874310433945881592025446052336833972501547163980648666106723261172768063847544931758556727169209146449036115818172446419508232783802722365144740270865158779945889331407360429865343354978820883720994493447808682725727703958758321424778570693386034181202510674829716179990450068980119748779976599426084547202277404573644122760301352751562053727704390737571632688478389010254575485906482483544990839059765050598763514266435167898832617261825214738094019286907182439779275645533266463270786662506431042757498865378424210662068214401417053670345391741839477999468714031365913520892032055924817236757033594543236336296925834987872383552888719560976238959380924024402991076407769350963988127973064021427943594698251446204705459031748110022344394502130834962079060342233080046799667333152518643313320710836967153043559158852080168905164056495124)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [20852496040465359324375874851792522,170825026807023427847508972265947424432,1475779287781467531123265267513,1290459744149169504698701631932690227685250,1290459744149169511952256549620465275922429,309494455527202688548628478,83085837335666717602006978668328937471]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1803902403187135493815023860566594750419652571382771630963349857167513410688428483831843660166715355858064383613858575784486202084619250523605999868386829318101656816284660650137641043139475013268345585143023415552159818251495241332209198532419507601455781339067100576018510185904341059295727080292914074773321422937853519101630269304861721586921241394815106042778807971313842254022061280210733312624645450036079188972544035940660844622786618361399550609014830381510876620632775033442540854463831568754540015611752443297675757509350386078962054318680843228094745521769116131298630506868337849218675931809852514763840694646691987350012279863967320041124945881286600890398204936411521012861361374713957197913663200560819388004973617918338283501938635851612626794472653784950978153946153138172903805809806674994511701601816862252293754482276335544584763745402220282459904243555155248753104365503813913454380646602631509547169466246371539328982418373799558041539426596065158244918371925546056714232301418736058637336720566815438621405096886419486318728445374682649996983604913313327883336965169335981344890729696408051982783579287119162984590224609916224791200524668649714607068459906078409200345564158415521184244397825030439595850961900343270387316628254980488327529889963317162966941860099884283569043127791062776999035012032577252820171106986269989588895782353168532975620170595069368959695428126509318419628526435782002868192416501765572010764030773698825639191473640890819333485263268799856686176604773443880961055931000244258029112637642877375141520585944275666511650145551111971956787590305503455781783424155285103988371176242609936724658936431559049292003868109083336448951530508395401650939931073548403267204267436139954882432831960985405595235974810694464940277142994223723608435920819175397327485333560682071366086810360869022862101392405872787199182685000886165710423714107212971968686867492424467556917806569265209993807810332791491937919002252721642763973035807647557131676884354949542682772348662650352221490727492954828106187108782015127656279086287240474869465750504000226391743685622698646319059513532569189797737171852277810934131737930334780119132597733246455338700190917630058923910775923955057794985176098427846240193407557621179331189821175298569439530838895556118774586044935180931909624750805260050832230286394894718804961919548101802415512719107421679518234269615863004366911797831184073862495401563733609498022000278730270077061804639606051544551626687573714611445723034353552035709138090541639265802784399588368148068804880628499268451043613767714256971978913088306463765461861689879195630231080135097788982093857002457058995275495490566242293662113404854597627791644795689522333442313205489975013104862652014901322689665555870315343289994815623243757608035145012309783246684612)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [19229348661738179369765019923146802,1065689731091955934230940349526163174289796772269582390,5811714022888029801576365822051827392553476824367700535353,59622146906759185426490,1290459744149169511950337583809447666182404,2060125674902684342549765581113,1290459744149169511952256549602868794812763,1290459744149169511950337872046420887661049,1904762704362664407835715394295770040435563719216228536325894824379922002450737663]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1187534735418644755078005094741371419045036203356718424339099996290571725874018814025676692507532578572694788894867314848399980281867048697829748223903873203701789120607225421749650761659194768656443443830903487890499319556514356222372051407032255656081713779931904338793271755124763555837084850506139334926723384835161281757241751732174359711490395292417450672348570877282336800508105550741149173640560384532737961986797026025555671643604846266773878791107562302190886319096889741837610842879024108677603572433007214912308586258237951031795863027584256182000231715557534989813558163280455471621597008069135438791213885468306616100694733574591810773186288000150849820145668796676167297104256856490229245160840272082146587701819687423405241704939686083044089453434640807750394639149613192038553407137920579741630724836675498434890545186479931137902554331591586405898880513578698106561280489081066372324713270414791337594582562253613570635754663158498325553080137066397398851053676159718487551470766192093094678369508823443851963417034936334493299979339431481398047225103181526045105047696830520363714879879758348501201730948297534203490673379357032658341481436251162767929291400814948770322256965125462905604195283940655984735292506609801938130581493311090237984139873536068686394376144097440443121081188770232742774061357356896203719580773089034397283495605801284148017005069708125225768127013200779457226022150118297237834895508494708484532549301324002620046022941338225051540229669712067922255546692323797259414496987595553606808438235053435083135819368753606845031591656266441957720883513751472389250363591396738702746059682228494085813491071681528576817454432450082640297917853337220795669152457401628558240263527162965800657238411782902424759636646521898417759127334714495871152889758530887655189872123397381363783031203596324990369898703408958997517840726453662362630269159610512258959052898297188667589939767440996436712974091031562734404818946496015413033471808959362324684439715556571125670816138114957535003443126684532065788462725274148792911123396694039279931029071840022389688857662248484763031680319206563894293944420605985067373162303622240078394626127443397113846353992188189374079134310293328679974712784140069684023790099802370216581270910612627458250417725762205765337972643451474705515621584316188709889779900678612614868752209794184498811845833762239585649174345262339271945345428751463018074600882385459735415574142412934252833492742850079715942209898057663767214882696743591965419056116328451352757116921021532663796815122020104002838076009946337314433039874155087626462289677920482561221024723389941731576999509889337578431261488679575847540460191727521842317619827287388066902069422628375107465760471232928715042768415895290473402542676458727203487338262733275232)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2347332600309836348846121053067,24499870344023634635662,5354991931365479707643102743391120,18301332060071407610771,1017759423936088553720376272200371306363179036167793558,454574999821002989960457112,269610677027052084219636633,297427630193229467627580314,1053677285632766189478837841679982890641383264906701730,2436561009454662725303052561315,5811714022888029768897959267132686220709105314956179303336,86603874435724113523028641838504268053466749627315,297414052957236851171421109,411048357058066173695519671,309521021252756572597808056,157526824236988183896664643979323534266,1125513014110854729716332707594973249673344556534229952,268412524105972108208532417,297428516826027248708742082,2608817508701934609798583156720924560618236505012847738922216102003004949393599430,86601287467599359421609531464500213460846141926347,86601287467599359421411456222511274158345583225808,47609561275498740268328944387334003652738072530039807832648669,47609561275498740268225495224720048898764450209477528770210815]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 84243350414282816897950985823552150846390232779124340254530387019612557100806880328045695635298758547302963100094303368461317320256082379892787819789444724023536418214190611770715348711302789412039344240794517233530196936334106863320226702599891037074589575301571506947011383052525062575663355132414748566492191764117811966922267654817283587340905077163282725454973324980871675235088226531349043452413781546340011095567156852674505189746277643911202525294025529293685517962789809915096548671127626652911928811036229660859096522277628478911906058317617503114380895083664906004595572787441408971172018035250525558561238086759263271880770718732388470452191087820446307545924428800640332795549919495056254429782758599321409403081908700803780752765759540683897725274306434654391995440866658908144742407096168328882396167671029362420992835576794604332967192714470575619246549721187898017834285290105347053434326350433868328952121998940172969211648952210279832030344020569901435903191204759070787629497924634313704237156160647524818517123677622561603543068317870353793841578816672855979982485573054748785605402711244148696278431226947456231561163604935190995247945625555123198541141712560769762080761837722834690486027002870659660506220626486487012446235628171658455437046152788816826174762609526259976621820322146401526810274007048869278968120106388940667171705505617517940785271569683971107934161098084722940907243365887285694824134891644069579050489247607249828162715384906998168288249945071305900269780763623540874008228895459909069645025414864147455848926019413890588174857246694305986061744126639993858963245765757431288385728692813220163430991937752342141923069635445669943127104456347457262706404286833223646153446291266366235029308047165926186292671656221819720161946910128655512147610942544249180193573360632835633514019676940476461900360644744886008105186235186894223140396907306226156010524814022046428217346550706391515668624429670969204278151083033892951560356749011048008875192277373540883859539247204151641685696819137322744410760295352567736058827735369356083061874849002115447476350697602609149796826294819640828877825005134112409949739467468192204245463084378945679705296990586147949842123596982591626178635124613023360949753703864791584821434895060305321619236394602489687741156449006777549718975637048084992243901078038906659122884404122363029355262681549155867365764816355695400898632264063110519815775542267853941663625839780124221416290866314115412940541738063355596917024844619359666813338450102779592872113679482831818188912138052871592118960676970116912159287831145861140556733887438052116260759794451117575458699934917218331143452393023883128648326487341399039490265833165696042335667851003839389929658114644795699650435409561167836763225235805917326086705669114364819986341873336302154204081213384951684553135686743350946486775101755395476233)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [47609561308431122037715512569515290474238379047206570945047885,157526824236991814216546857370306637251,1290459744149367588403171020289622376345032,16771450849039178039372086390113116438381096398,5811881645069379812130568958746714602087505059002973056511]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 5865897338572112231576944421238362028529648544935009033483866049086817388420724483784657428345898218979565334066933979254570735315398483768256556072305806064805763945892753147863275353904415283211045994283086507681686051250717835257820319612998086865978771908359275314785413028241488916076474374477384135375984653957827792848417283193217326487279338901236359828058273392623265865319572327685773399286576200021090918063780126985332725571850500596599662038154854310705969450465313596264723689840104219769550056540028452813419245096722669232355435865310020085497583566243836074154906983233491638443358828988256198272157218060761485860468291420973525445442963988449387253417204444675088345248306408814861965975928759129243054562883957575383055732192337500525881111205964250977621705402902075692697315100664246667004309095519025830001375736132040832264226844428695382831139132373078560692706893256197474156169583262555259095163197005885898741531723429579708905076284682257368828657817037471001196153852543466197641779668586200726075539862990634542398414481013253583228680485862678549967148563787435498773823028303787538889619666792172524626599003846103276719346568238757412982653362891552829404537859610796758191280491704249324224199013681223282935092670288691166334816454923192890488375574672149551980475643516713519674147160202849555318899747802282064748505977230196353740093371435667357998323592585981902706935000949830654321219730232096411167809563036180906093095832361076603319961763794103638117862652211797040081825978268887666102326724659300401127446671655944096803797720000327553080199958084347923084910741386115840088969982009880390449049038379465303313610407535634850181546266053539370145252410896073164698050880576822947825502496829205882505445353992774134334898417802524184229793629003752740958182737781953773067259789858070703593802763222075874211301738784905188174046247025199392511342432985178924615162360659384839241123058442175742808955569853335371416602841917856568902433708840267331903705127166991931563739245670774514321996155583979921465433973601937562545251795711035361652413730521405309395762220697321872537229971325431830341528490222064229148032658542108637647475036463220659281778484374935706194684557200468884490590705403010210565128940348806507141597512137784456635568479649106461942804455164555931946255339565418714346628710458445424829159800051209592368926057421066640495056230681131012356343825382740803975049552450569679566233719577202625837810135527643818063137920487990126965603115166492287439944955414613657849056055915532730278965549165039650860363933368274302802303720331180407622703125808723867291391272094370567263247720919669378800735560855203164201721203002014680854416114092128696222725955129262900842134361245524356767616708416)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [157526824236991813626251047011600985787,1017759421393721916704149594410110998359142417006653123,2179001771400719108129383149255,47609561275497278543662383428519222878128974950201442471669472,157526824236986974971421534082917363426,709437746934552170985649709947341443257514278387609360,1851293602874142228215729285971698080706330,47610149798691435907450388483961544877214546372745960214130472,112547044927223793573017116307029109374929360187179,157526824236991810674483764841921015722,2476146060552407828279499583403,97344072639619860550972652626869676376596450148461267196665992678960323428884924373399139474440253365,157526824236991810673961338489053015990,709437746934552170985649709946132517383836658180091845,10571446224072187191643500728592193035780812759,560002904502200754633809943032843478155554285012949490850416936303145177494195261090872709609771143688167,26947612761443098137635132341612434071390263240972563825858215237582123007]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 25162948961171294378029698541071806739160759686844723719828889367809063365492840451175810217840493222053051321925418264084844106609980788209826936831107508695062508465543860667175253989709837251061241678888659399434419883542089646064801376713231860928039722980032287347217523187319346610727452010840701626449453816535910786122356891248440102356539579834151210832557476119450302230087484834735161313088442996983183421406006393065788768034463910010198814362908674330434967774646589943738428802003132457656737175862100730456938696147833069748850817299603243478472226413920787491021706194201358421320092866336964464667076158001150342430377923904837432277348459705189727759091569371871529285350957009215623833141610697471768919220794316232354947940503295160086047777013517437485706359957021645300861324113142611797675466192699631698945159306603099704699913736421773957132833515767399569541016623717247334145078189904638106066555653187303957491027910316650629550692112592696558929993736786714519059119443946257161613793838067024340491987532642218849800782032054755884161654001557010867549716892354502095423937657234112230004968458312224850748502895124434778578026156872671990846508107202140181214870970180784674108725486394789586031973888824481633027297204460993391325067426610302090727181481343861300345644867867658672231594603618166189922769234497840036418107154097921471703998481615339925021514113372851085852329480003141281342389262544540467107173109995073428402440799234528272327095671951102413415743882830527240703388129484761021835437367348083451821677629042974041919080940143582503376318042363259206640777141840050429217506805216232380884725815518061311739687872958304289138189029537384014601960978824258076697836029873950410588855170944105128989668303354774476618768450386644124545022821793520276015851082906076692554990424461596005842483984469556013122913703264685306363027821158794814212439625159584745370716454421754521804157282535494936386534334175364502724613936790474296252114100456373047874178653576992160393757450739568294561938924625746714142335475924793808765397286660855012170303872088171471807289006123650215832045581164420836660107027377692799484565777890669144328932063345404328353927586055151210014503117105645016499158827756935325628811518282526420053798900308407831043718421674972322977016919602385782688949904356865705568773041093855967050834151457754217614045850179649844180930838958710593163260502867130962076658851493103866431275827534998475277162090994228164985725800032260245398639160604757538453397818740574242505024644452852143837167851315128706671989393179260381743428320116449388275401521906281728418256110729823270343141624760524591356862760499182024240124805068336492414516422259303400464227840517534581911548139865557723341219907521442547080)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [709437746934465046070997145967725601344045282132553793,19229348661742164388911294054297759,19797454201050106868176987202810018,1677017851838085930243567935376743604056228,1393922866497201718997359781539946479513770,157532179288386615609493239899232301245,19229348661742164388972866705453345,1584713174796946316913387270562,309521021180690181391151530,149924511533462049623175596,157526824236991813478677184581878051325,170154165559544141327468684389588431359]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 5969370538002851680026823667436184494210215787420723076424738517031403301837571619993081974033660390492946721926169648943037583614400585551961220970247954974795074570402689761410376727539774000349055702096319978754698458787839415070380005829515557405516313906819675257304446994036877188098899367354177459472433787309901003185752901174452526777332142976180847407312371276492101463633286084719070599442287312943276415939087742740716746612707929388245419105262935848353563553211024547037583218031108198734494757308913887556090666183445662016540497207422352084591536473692116865509201449777486655596852533560717411070715713060549537276588894370476672026297394828573207200319309755385213359478806274069483934424283195632714625572677324868684115566427040941990194596870251916688915476404896323894385739402270772725829619303623589010886751054948661583342242720902077054214863145489598882533112482182045708095946521157904623218088818312113686396324713273522628801762240382292955980665364193539450259391568589409246869891265392800110274072897556516376079180280941610051366977965076662057502385067598375961923944294465053336670941520486279660773134039919274033059463712511624145224521150751802091201724505538949352805904041334394352022264148368282139873526110091556789133631047971671501923395099859064878023428433137047014663102885595669069447427236501278400141466016370309305756219773895990824172032131994360817049651734873144078822432764033124576824685962711249430966349414235263463033930018099258053772988820379726386665061716665662176995222175835737085701984354608015060743360935952382877973229548841511891092393887663662920983391079093076313243456159982339510312475383494040968119483724727562787323074087175651875923273153106417699962128487043389142768037628963214878555337225359466374214779843348476517524724234980451015632104143443786232754056980431600195365910439912147227038779787171906790285517273749492269410318039640738650926522730911731778261194385954390455297571890530974849949492481698172475264485804720382375984259548599434045589996390012407429538969691167960840795769472605502317352042517585695244642140059375509266281174531888984406662134788924174594024449322212277406730192786939435371015113257351789841926298467401693835561239390027114146001246004039991557791622270684555918955973268943040227183218885023824679272308929031851697687261137061682451541504461312417312926666368196799769085570721040315956008093032794306131217637824488736945926437193267199995886183388258837203782868109585205600940932678339072849435143278653622704661938128571827854553177159773910761358470541623207532965134373540293649104474868559865848593996214385459066504405082411755623761859420619419730275842330930630371051473005525665844680408281766117226713037077079351922177540560675219653316202908351441103532454202551526988992668868103974123970740590591656)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2347332600310322801377551479547,2545491260394803104505010221820,10571555124401408484208253819190839190366352126,19229348661738179603989583941759821,10884054161822062539242733219249187808959427454,5983572049749056736303515985526937095672193982127110157194,10571446224071538154574869353954478454530274215,411425156752437273840221997776685819635526649295829702308143199154,205375137416913823919971569908702671800,8544966784028138358514868578669417358128329965486878940655850946082142060731180497788046127559679]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 58878985668227543911800722366789952981490478102840243737176426998242041253307445916327284229368050238735270025927418370314643015769396262241975314031234127685234193281473171094884679780188505746513227354598393238092262518611982816419229098581684809556663363781867156758752447834306600221512680723080133656117840861247422988592879203421642053153296119903056637605397557504120647739689850110482046541962340708816037554642217616502676892246776801722224943369100587269516530828213414379604186257448701507740979841809101405722302002460272765535197767819002960544252272385663987707133352615155243580779232078074873156548862768162118636729680959095587417018932071169944272945871186250869949149019288180386065678563476835646206182405124279449448453018338433275662259301790453933314599722131482954961994029525128427443757135391988673186757131968366426809894745095861254627680226561803003886591148269536546404834570628806017534646041303262969655136041019637943968189572021263032740344702175359694556409850322720063224595902774286090753100123309171020593046747646999865944462390254400015736121313017016420694817623550707514973263849722243710429943350614560766085152049463148394945623214538106459918248359465186480047767308854382351003804879135898298869100580125685300471388379899306987945488635970451055284817687949562820680809350696579759475506085991038027675476028228930536026071779112351603753083882369173002784300136860737244272791458387933286482865254817510522276947526326838032221063875151903330458515728328802807477319605566018565934929757461453617960360183137789593267284344831037333993710722015615642395074006111205678819590118587579449088198076011417934442620564637864870123022369493677241764074301366915947541324362542807911239329391789460783782456940278851221452632360166189068106433981596271421492292569243139610905820742217318292394086835082801946679205222148040822120568963745558977923713354405879940541438173637736188782974466202974020904452837743559065589588147611414617658419265715189880122237162992520886561188440080341281519781311104127471993858609114758946564501345369564786378288000239610752081260245889303727649935793960714028984618957771703323802741233974437670608798550564711559720707641980987318416613022872057097568792890859317179227607092583129554760927962756946929829678888215137253621338091662266760476435952434786040121403329951141582424525180386433437928764027000554521257237516912901896719462838224746467343830472307737801576829405376133784875015837137067197395164137304945934968095297407020478421355540208462890305677589702974753470732146445714513339982498481173758381983612354243493757940385358562594258645618271805241629895930337441848204988814752160617356282792197378710283614992949392922045444644824244916483967437422550017554476772630073858882571696966992408792381275394188176852836)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [37548695150113404041563157301726492246410337989116436090383353654006150216,4597060928292865976038028262283136799620116625736161319822498749903953,20771366359741890839132004944639058,5397411971245466807933381788950883297177793813,1328619891826989082585214072827186626065759,157526824236983348193818581604387157395,10571446231384644890904726488557884289537963450,19229348661738179027473854983206383,19229348661738178865335469083489776,1043083781142477691250771845251588057082667583081688655110484929828261421680866917399189419519]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 115803581149758956730193091522113036293752719130367161280096056088927441563362773036025162943023996372069214007568379259041209301524325872169856051202099739682978565317599643378066939933285276067461231328233170471070677184541005114321381900851725263970741867512860272811135022095729101762877934024497490365367467404586455688309680063502595364154265319965651339883458529777920893443702525467877739406105176895780531500004611267323290866458729172541639878582554767386575424900861389170216245819967212728665249393253945465719258971953350854205384301103221236506958666020289748012142877399078139030093421060745443336818308870524444874365588445015636974170622317960413578951551390013487323910071605533048318219671495939634989600928939498235936076701611908334953601839812810904158019328282835529887734998958607629288731779382431986972834488365869157800723511322223284285003347702170225917229491845931944272456244078466585009745470268044181761576514835974984654186008021491467570359348459195286734552081770768866899471366758895336044743100354200913980710749912960134574009624783938344338599014650560864533360235323523869102757737990843830490354425762797839549047300599573377746994476828612247069550564713700915259701036991473188522112996350458724346758033709616321326997867943363471036804129004735766911017165922522758943678439631231052650747697991242807616486117656188411857712932141234256229121644962822799593395140624908742342129769454093153760312377200308022767251788122700684506545022291942877593598871218132267596482865064973966928135748524772887289128699130052806193555750265830155245471509106110368955473154246990042903818541951407113546594176784854974788261571287833417654842070671808856101245760083406728857977330411870872123102782440595313240232644645275812343498215304035947694844618532949136418313340619725537011629866285254977132778980610123182379290530622245069219342420683461156625272722337373868879013266494017774679414704541121319789485547422203489797593998063525142141758717445875713410344773293205206394047837159863570108673947175360260169144097753867554271669638410742548594583514872016972998942190860278789622567630792226119987038456345753255963740579808943582493107804789379011449938001460857527947412645201745287353820531930954750735071318968681347819665594691698898434644589449235210736866333548091204915531508463666060181939708567785861120418566495305764594077060320303534874302957257866552457015878840606459060687635953301034196613013401788566812479817391711832823440385925351256519018420538280450649830784119610078602025516446723206414521705816747057468768810970347946582856751306087725657959249730693896041876448597899713894243258900277178748387650972756213922721162061376450383683494148173689010649973268001407280735584169271521177752897433271222854611236853525368241915281268944784468274620)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [2347332600309836287272396158577,2347332600310178686189475624888,2347332600309908470211833395131,19229348661738179603954399569672139,19229348661741574093094338278881264,19229348661738179027473851761850353,3451263201367304452060954959079596455252228548015430153965293028571135]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 952489738234720796641051874725886495321381700816106122183674004590160334169857925198162722093915178718808688999853149346605243427481794566099496388107974599594332517501532676812759671229985404772040782904159507522584007740785648064353737420886920449979445375702691614096924157904843768121339939953870614956447504358493693773385033469483505658036530445062325099325894787632817620660564263513684110583669690571444370595781831350293885377255369484445739443525014880402632244428214751996359784051222141830346927959623744308153306697154929202942826974856774798692610753917509370504371460005843414757244685824465877311376985040134271012610244127510230079226532472524431147486484542303252852753046845471530988272488288673265562085036125881105832324838836607388097410896186718501931982858727678964813857209817552866253026511565165019941570395337032952129767806679310470562223722837446593055823643720859782712229671400332339091294085570384599157956838465228279310559936341678966659141760561469398519873043945624176552678356164414291791391562062938604918976302821189848341586873560383249700669405652944360439361177161211290211941125948418548770329457053292610010914186109729471518281245349739038995222148782797463841658415114358637648890044694959130086976191402321506992523887530039001777372013049444425851397312313605871008356115704358658686711086313938675555266256598939599117883634167268899046514205367889795539360097912111653474135878847056004150280217854947875051597951751384066183126446397171741740617573053046113293670304621385036336658271926317108645613741338856886997862656754415648857105339129022311166140746919434708719563371397605745726102800157002801182472539645787843246546255860532344451730215758489359957642585364091634847545485154958871401727534051378765902425288465247045666265579616585830231985278314507551685817217976507538309263846198712669634414530665029302070005430703610487947384115262969875806200941144488870101002669156678403431201597697207950883918264629857098497386359444442473787237438452752756091688979247452320475123683799194519081273203749759888498280642518062822631943452319492498359458443641159472263417924859514571810571518330033011935545924340402548652479644881582241118541503840068023085620471947546059099664601825273912481254590885426549048248331765994060986198091095502670259242694245647088161360597886030255552550248997192932890490291855350316930323213215541651847181690006372740434716490652590288431162267685966366043777043922268336309000756989988348406170240027655069870788201262478659214842098862847895047568384695497946812020753017328315525095355811828910278387951242913167287243615620653120489296561150762749281684262769650933214577645651806710179772182263027970341138551985122941702842918872253588375568168276131880148355215652779601862818319547689599492032612)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [286539624061259312410818664]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 105 s52 30720 (Replay.Compact.unpack 105 30720 3143081664051599319256384573804557425402148645293975465645064894424639178308190978769625692261788621782577295934484335803732934016333629234602724842295365254230251389998367807954843073263973967923209914863575302926232919377540489107130291982804432436431460009649945457859566043312844816712286841620808621707474182752886959825478038124713393342400184023034741235886765320405612850979524799432659983254177510841846359831212410538267749450006601267263791132741860800872537126182974210144377647305453864092960316229902128647608419831316576874390576952686056846726950582318611142024456015741719660)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert033455.Roots f) : Sat f 220855883097298041197935572332685955278109221897119271477083424134529024 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30824
  rw [show get s53 30824 = 220855883097298041197935572332685955278109221897119271477083424134529024 by decide +kernel] at h
  exact h
end Packed033455
open Q7.Orbit033455
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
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
  have bit2 : assign z 82 = false := by
    have eq : assign z 82 = true ↔ Seen z 17 1 := cell (x:=17) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 118 = true := by
    have eq : assign z 118 = true ↔ Seen z 53 1 := cell (x:=53) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 74 = true := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (220855883097298041197935572332685955278109221897119271477083424134529024 : Nat).testBit i → i=28 ∨ i=44 ∨ i=101 ∨ i=149 ∨ i=164 ∨ i=237 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (220855883097298041197935572332685955278109221897119271477083424134529024 : Nat) < 2^k := lt_of_lt_of_le (show (220855883097298041197935572332685955278109221897119271477083424134529024 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (220855883097298041197935572332685955278109221897119271477083424134529024 : Nat).testBit i.val → i.val=28 ∨ i.val=44 ∨ i.val=101 ∨ i.val=149 ∨ i.val=164 ∨ i.val=237 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
