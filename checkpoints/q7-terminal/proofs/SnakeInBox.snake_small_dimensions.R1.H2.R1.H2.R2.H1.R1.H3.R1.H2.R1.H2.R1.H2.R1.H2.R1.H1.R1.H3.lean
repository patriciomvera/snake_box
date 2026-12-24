import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,52349734916,28589718409222,46181904453639,81366276542472,151735020720137,81367350284298,151736094461963,151742536912908,310099059052557,327691245096974,433247582588943,42685992977,72572331266067,72572331134996,107756703223829,178125447401494,318896225947672,354081671909401,389266043998234,459634788175899,354081671778332,389266043867165,459634788044830,389270339096607,459639083274272,459643378241569,332092513292322,393665164447779,464033908625444,340889143185445,72576089821222,72576089690151,138547324489768,208916068667433,208915531534378,208924121731115,354085430464556,354085430333485,420056665133102,490425409310767,349686310080560,420056128131121,490424872308786,420056128000051,490424872177716,490433462374453,94568470122551,376077810765880,393669996810297,499223113076794,156149175390267,164945805283388,437658516033597,446454609055806,446455145926719,464047331971136,499231704059969,464048405712962,499232777801795,34094682180,64700649542,68458745928,68458614857,248518890786891,248518890000460,248518888951885,565213677260878,565213676474447,565213675425872,31947657297,33021399122,31409672275,31408623700,33021464661,31947067478,31946543191,31945494616,33020809305,33020285018,33019236443,26577834076,26576785501,22281818206,3664450022650534889795930886239,66311589984,67385331809,65774129250,65773604963,65772556388,67385397349,66310475878,66309427303,67384741992,67384217705,67383169130,60940718187,56645750892,302267762492004626020765805,274910391472238,266113224183919,266113223659632,266113222611057,274909317206130,274909316681843,274909315633268,257312835670133,257312834621558,257308539654263,556419732115576,547622564827257,547622564302970,547622563254395,556418657325180,556418656276605,266113761120382,266113760596095,266113759547520,279307900129409,279307899080834,261711419117699,261711418069124,261707123101829,547623101763718,547623101239431,547623100190856,560817239724169,543220758712458,543216463745163,279309511921804,274910928015501,274910927491214,274910926442639,279308974002320,270508586012817,270508584964242,270504289996947,560818852565140,556420268658837,556420268134550,556420267085975,560818314645656,552017926656153,552017925607578,552013630640283,283708095303836,279301456892061,565217435947166,565217435816095,565217435029664,565217433981089,560817239986338,560810797535395,2436534410725430145571917435044,297428516916237805762154663,3723878398533872686337485443241,4864100920265314479,3723878398533530390769667051697,2466273990020038690388198068402,2466273990019768437023133438131,2466273990019768175309298045112,3169281252668908119269103407290,43979001537929671774399,137394981971901297703154017400068327541227433693383,20852545625784340100362611724095696,2436538037502888989452999004369,1399395301482718075627087114560237951291611,37931045989389130797277,2337456889275198402072368681183,37931045989392083587297,3169281252668872081673844396259,3377255188124370147898277368038,105504411879,111413072106,272040779628483008852365549,112486027502,16771320209857839734389794407963275239895077112,113021456633,4169522296563682141103287046394,1911609144309572040648746340603,3525801946881099906468215394567,101210296584,3060334074553449714211733901577,309521760131528172886528266,309521760131528168855769356,4576185047929950481,33208048925561006493973,2466248599036051936418873250071,2535534550739270582694312939801,110874038554,83493556507,642530209001119204771914347996288599593245,2535534550886808491091391189279,2535534550886916610473971421472,116241764641,309521760131528172617109795,2505891698054791865644159373604,658865096222756303902982649870322852565285,38075268793209763008807,3495149591802810665,319162319768746440194658602,319167042423459685991584043,319167042423477280056840492,24795162540335207420205,29517817253581004345646,29517817271173190390063,323998613415072910710804784,324003336069812545592398129,593744332591413,42417525049,336089347386791491111817530,336094069753274360757031227,26861305980577678692668,31583672463447323906365,31584104809011551473982,31584104822205691007295,340925640961069163683057984,340930363327552033328271681,32174472690159508328770,43388579617984232886596,43388579648770558464326,4143681137921823048,4143711924247400778,43978947494734143230284,4215747529126515022,4215778315452092752,367529978328339607594733905,367529978598566581426983250,35421207775309452284243,35420937548335619248468,35421207775308377755989,120960507810134,129756600832343,116561923903832,129757137703257,120959970414938,120959969890651,402469848453468,398071264547166,398071264022879,411266478346592,402469311058273,402469310533986,411265404080483,411265403556196,384457006108538435426783589,384457006108538434353041766,384457006090513040727282023,37487243142355005411688,37487243142353931669865,37487225116960305910122,48110946171231213261164,48110946202017538838894,4143751515256983920,4143782301582561650,48701314078767449182580,4215817906461675894,4215848692787253624,406215605132538870822867321,406215605402765844655116666,35421784306439090868603,35421784306438015291772,191337842971005,200133935993214,200134472864127,200133398598016,200133397025153,472847183614338,481643276636547,468448599708036,468448598135173,481643813507462,472846646219143,472846644646280,481642739241353,481642737668490,423142632912737698654917003,423142632894712303955415436,37487819673484642947469,37487819673483569205646,37487801648089943445903,226526510551440,235322603573649,222127926120850,222127925072275,235322064605588,516831406297493,516831405248918,230925093015959,230925091967384,226525972763033,226525971714458,226518455521691,512434434576796,512434433659293,512434432610718,508035313406367,508027796165024,239722259911073,516831406559650,516831405511075,516824963060132,54014336708352823988646,4576185049811194280,2416724952245224838518158954922,4630256830222438827,4630256802035929516,37931063654105624646062,2228558066273847025726026191280,393640733708722,111947714995,494823455625653,115169989046,3733767406867821438183016108472,305895130336728668459372986,101211345339,111948763580,696978715322273208261364538733333513376189,13738277273484343004250980930646779528030589379,72754696645,87048562510824029707964871,87049890856572108216078792,261159709220025824889737673,2297859734160186512993977930186,110875218379,79794122149425116526809551,4053716875230843345,111409926610,59622146906760527679955,2535607087174017300965702504916,272035318491314928902377946,3296971418331779547,1263271718942948137623049582636659284677087,112486945248,102285611489,4053730105611522530,309521759789261203912298984,24664648149867536805803188774506985,301058836456195225305223658,301058836456215016514523627,102285087212,696981374102783336587683127520878750470637,2535534551182064515650640187887,494832045822449,259947093583189105867461107,2436538037502888996056511517172,2228549598922160290212132721144,102286266874,696981374102832885625458049498727904449020,91545702909,3377206820907361338047317938686,31437053366340579103231]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 413223851132641029132636422147530884283916745371766597832585325424735302393625733655207297823696218579589734585244250699875568897152867481711685461205380276096576545259781781517695679834744272712476721831546491579448160488282025467509006798162423200479662934755368475016760351632024013468383916841709223579398956889313252218493520567867206728095877208091517892463100903524217530956674112531820745885848017033696150177379993073702772322260063579593840816268879437185322363145584133759379244123564030048875707041262802485565467732724313671842557114010638617742701181360720841147255114487045891890965320871176395264501848144148732863648713903588157965320416079404699824759208971225585787774234283711055186001890171959456726976205779113520456470312726027738420371404440502314386289342187360192396157418026066049250716114913156455166689478722153612523119075330079884498503305544919598444926925865376304546615494224234174529332621026049302944861469571652930333560701828521194068602718934487316995546758062657203422205321133831783788822975382147097013390241390219344697554036459271562043506879730365936275783677877539460242394485471003741170928529048979252090914538326220562098717799969622700513638894602673822992860461450298119838990964369244687221465724430137401644595158638392313745491585492548147283152878670461147682839597207057020444063053476188971450592859763608256180634715716037824968154343535310331635407540757171847677038320311400396663388017577927635024750610254529277697117872007067436745945874131539744270699060190649017054500213858950421981501810600433427621248874650241165611516246473507104905620292670538436718339352853214927751493485327868851239262375102424160345064711155633846458138208168469544447044182883962150509130627658971412601974650546791860303243633544367305407677796696877456418766029076214743509054398259662981912906968391826213348725757514786070560356391716545041610612843338885673070268737172417784529489084161491852147480269189423063229824093401304593023493363124976149491614401157050456979839320502910654788473387539207925695340646741699407470959295209063797938055256108193892311261703776904197724167546587960417250117587504343181917497088914263576706581105591989197092455731725020301856108104682819528249172055186234954718293720657970435054097377533832059240169207825314288139329395414126994413397711707693519722715644205466249580406953465319067381912255030697759826910405239523985238742824723417705751298141163876498434258241020985812323548667826483549365218579108765974448362839632106165298569552672601134164258405694474349606529999786490061062605992985646643766113124631210034339622353776066019590665405188111416763024179511039313395882981860292516929911251494621541413301413331604571094441908389979645186552843154440488062293402390979148111726689441514864526658993048846461412875526543569888339120025357061872415347296649110745464255810371554424801475287884441004439942350433796786244087532692429216842972632172803096588945046548367661686723873238199608690042067333948287757882798547884676851330964083111052201866933770597497801387587006572147540770738773033781382342727074123829039017228134739810131028259649570079678889929258908378361992270138812835398422186511359276988072043212025304052223407622067415481816521424015372179473991682407574735422630759047434853501222422407199948610598508776462592427056070913989729235228869843762825923267325314352562573318769351621264343148954405183922302256879102720044626913002620948868149536809881851613701219841672296654403933020454406470585630033088281103706022092354831823961205503904133617999946865081619840667711553936264638695382601698098261833521590171397028428801941410015209325772915071893972383095936345949987564099930005549397609454597779313028895427469921205907435059028520120575697797674710276742556275896572003167105898580724513947835668813006932059740714138234352400800035161654803272488064573221011205445162761466341262316616729208316009532214710238819581973873386657911080908279936825692327153252875794272968429706232500438892323412727110058260495282121940668042244136198996213002549318770658453171691984746852381883657119062049068712123675477032026219085203248466152607828385353170946)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [57555030535047049515520,301050571432061097470530050,85639795204,110875087367,92084539912,3377243094290768918002879107593,2436538037502888996050068771339,297423793883118828311482892,18256347681333354156123599628341775,2466273990020200852962547634705,111410909714,3773396000105323967916474634771,696981374102832885625458265680306111255060,3044780834851951125,1361279023846238424187659966608034996687383,2060141394480546736185683612185,3525793482629348993020049101338,1938453072505084509250413354159590314480155,272038565190435066119492126,3763601284147950011257085366815,2069153403604909313644324564816467725259296,33207976749237968671269,2505885650621626425152468881959,25151356602514042871755059865260586,154207973503776638429307460639284564523,4630256830220603948,295010370147117771402613294,261159709220025824889836079,2505862676308110847569822749234,4053699314454565427,36159041524856930374203,111411499582,3377226168443706451678214754880,631633200001292682669240756984256817009217,556420262859416,114632069785,91546620570,2535528505667450616566849016480,3477168185890771617,2535534550886862565076735365796,3060328026086924428792954491557,85080409565397538043753073525094224580,85080409446555293977154618759897027274,261159709057889641234731724,20528136021723503802565896333071067,27585225979347966233626728443548412,4053730104536011517,272040188684022335027122949,3050424501787622185336264332114,2535573241236033247208534971225,116242682714,279557281875306195727943605331741938205649397308117827862117922281067133932401,101211870067,1377619888455442716845131916478096960525244,3369037809536471997,3733767403473152097080580903871,297428516826132819005346771,50825570858252491016106114906032319142314739490171314437493741,27941653073499205672166417654075439010704517022020678608280225709016486911]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 995538714515621332454706018734249211659454630345596928074305834927793568055435575908399245147883609146737458856762238188915048900074453419128134363572848180551110629825477454854312922734078275911585982022859891391843844311316218242782874099183980129140228498402426845504959465489574524334274212384425054022129630370876327910429998379364928530197024822315177551456169280825545591942841786968690218165002440437362101409664621101129045525039386754958069153285955388604375367822513871020897387631715799639049378403227340174115195505045122176812451415534217556460965351093117835427354514233467486343754532588730654396351141118952227364535811164708705616078736523255565793771399427885329360550405912178728425606582657560171447983492545874263898741869837470802552429760893299815688047018378033539364856738254056004189630849379304066767137733259154022208215038059437133130320427633959833648927660427633743059884723209348738686181353152647722275151594511046940512486598492201693740339242712709540206447677233216911659361854533652026307674682982756255067181436362712354587991882781876622365932907520451624398716936451345971225946525822123351516146250208095439285225634415619887436969488236392995333489824947454736471613880423455204703551708500797937673064561013790957520896058085119131825751717556566791063133226145673904628555831596195716316860706894569630301402726453847900444598082266202854163324439273091945196538172793411831639988882539736284433736048091037081156111274580172644442419513179725179899077745168205650191082589857612724898454351049431157011586725941020423893645244315604141215036907464407110636536212341689827120997107648967153737581955372485747959007909788222313392323357079569741973817796821369227968166445591904065384004846227273002267743253680870835425239660205081638173057354015198423360807951080344231833106857040546596319968090122523339711220693107344085005298339801332912999899001652905069384813928868751223935695379582796029130554403096520990202330899559773398508548297705616767877551870962892301648712979308869199730003396883553865317189030281536331729271441999523832597969181991486592696111996673053704645447495094897837346650175612966853050686585961525254029424535379341288560924997493646851017828192562881878310094269885774810961242462386379192710156263701777842508453362998566003919871483404138057439869579330090838014080227156943468759889060855518888003061395763332241287002628650687355859130973099250836439539290117357985575665889394522480185932892697051044018200894509976452923154074931723674244122077333183628169223720379926445426715041707016049524205592598199721058440714570549317127394118563877477544897806925954105504262877364495803305942864924757868489582595703192396830024296244247769890462692477792762620682780749317745954871874351346373945874621487604811615584149596461091011099110251140111465038117536172974772010816512818082266076350743525790662913965623860215349081606140953720223621359071168972971577628567294297202914632455070383399650462)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24989077562165530448401333295387654,2179001772729533281170834887687,3377240670830688905012785583310,631622565933907760608991022519300987163855,92451174820325045442522562273227908278335484859673,2535534550886844546280179373338,297428959638095574791591195,11285543801309209648745429964921550554983699820,2337513715282784948292176713071,37488234042038052164982,4161763684406007160,305885241656811698594649528,205376111140952778430257856206034572736,81881699810,3188929012572296679,50825203026393222295491733244340647484498947777412304703723007]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 102938657141757878190557120384108962339983793417088720073261602987477315592724844359498176919643401949346476197240839342860022898009505098698361921650955005251658101714622507721355241201463225458428720168534091076997730104077170196645397665151246926756988621936401458478596275498276274232374486780910475469279254941781171042144618716560200625789769370894724867320147741204738692394096856590153721171100664921804526325296338464550381561110678659683939779061717496196275060817801544451064796491961675029393787756211116622815743479464124471756904226276273239436869982580827414013813076043692492933538681892015294415007871225875463639536006912612319622903499531228549430661363102978706466501254530255401977632077694794228506701679670942801214864519609083214817664629390380386598903591728093500191855916839697766657079203076263924455290544682768393859135347103642182484281902402080023022818218804626708408984359208506047112163883519628820162682225276658486264829109102383770159789956949291205698428110296539057165721330568588785824777407546289335474417383563874105353820661120406305612374397552375463586220913035007632334461795392149514834767390555292190117714633421257315020613234911206652139095705635317922192059566430463321283519928477139716605300829574533340194319792094758129394936512212545043225048878562209211720937368645572477434746103699378643468902902287794322704827283423513170529450940938369255803784714217153154733048328829117956606172596035109819102851677444651148360735753697205236070108430751376211299523121997291447969695198553969505897112106997553876399089743535081906389133916662280902064286502520242696470157312048177476170209691323660219518422770710767970677496273254416062423788921805042920108017794294014379374505508497352449442073921095201036668960697736545582619996658106934912135984497439757847491169993189951840223213181547012175170060593208782771559944527184733783201000958539115418409334453669642383359024430178851116385504217864927893049290691933233066973617734335883250368032209580490421594879875970287240626695846975262850683014249721868287082868591900561318727022143601614074110108006201868612219899649557149175947509474650109467220690178298886978323205928182510309397783383583289688760671456454930152967359649878754472529327125937024109391880421359644171653378037094112086297057296679624264797659282508956602586028257521432314826789955798335026526159956266934859581505072070767495554753522859921219378020737770076420361636157826519758930406663876327487473727712856248553397780062432102195897400608102308419705068436645986213811012433387679246856650638601465477975782263149055942291809257206273674493767954075015213776998052972737988300064917042830652190477286877501122594628468372249628542355771611422976205531087964655732380427099639707118689729437673975643337013787512831521856450051508814268)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11285462126229988632062746943671831133451851275,2476107384224474260748643505678,494823455757841,85080409565397537748298897181458961939,20284638161718386992835151904282133,309518217924318261964445206,226643191116515259533446286412783293982,658863766345723427390424540610188234331683,111411238436,86177912357,28042438110221288936999,2139393735511185351965554251318,9817646994826985257848702226798137,2139403409131531649038405375552,302264220284781517201020481,4053730089503626818,111412287043,601691462216402100540565225329153320901822649274603088,110874171048,3945498561837078188,85080409288097760022554100975417300688,144237546115328502820895684005821290200,559777421822544435681559371589468690500162078632449771,3733767402144878424183733360364,15416453750845174048259306918647536,309513052259448690256647921,3367464096582479085387159049990,3367337155239384912206964070151,27586226367891141321414389369804557,309517775202462680950511438,4053699314451879759,17525992734859062564842389647300439,2337410930611678893246416852878,3050424500459384547833505519503,4229023215817616304842096646034,144237546432320941981885463717309192092,3367460469805146348886271072158,4017560535131854758,41525489723387704187843062934304684188932022301043637649272486892147087276,12550309174686335897338678776827838878548395679750123854137898683169901952684787711316992490510267,2828597056545363900,4929068439867322683513384790496172402298602583012410005453,138268063482023073621452690755174967759072143300443565996072479765188020018443200959387614,15360975022965794477221976331927074038066269569259945267608656650797101992675543488511]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 19834217289838241376034615963460848759823498744760749428093510080751555635688463187981323173684552074219321550339103154862363052362633848311543853745688514663457923302519794596879851286770537610711501839051266190351220721960281951342110724955256766542545100987366623230903513035003881156824090423487066353824001671279926350396872367456952763998843028050201393324941234771756010781170588931398659014023871344896635244955652633515849943575449445836729489026004209126070761651884405757497261201846656995213460621126935122775530225795159593857072140754070222153767492502243573858009352388873269649579346833757025977558606648408255320082214005385204884106649617423871878511947470855236193996057075396516856111474068602136543776429790062983570858009970063913465133282738410080752643678312469040050092862805567358372299282663838084251261119581146466769491058875373896284542931048528669207272708488456564714298338165112746290301726805372791621506283477196574105118866606692556193521661971336598254801018503529159930743085389064794522238836195615308731618479900988360651120542491908126074321358118040699387204557003243006339370383243002065295587325376410284631758097547539342054766922012000643165982873714522187018150111692571664694517353147870981755394770761550549274615583996636329318235883059444492571273719078240968793893494409290740940839028052766410058173902739445391205305262711301121811925815213760766672944781664521942950503823221201892002152998399004190201301689257935628862308891900580929403361090027195854970186375361626590801687808582151102409646275557173596829588789815810793938959943847004839825678135672744432706474310557114205064864645473752880648697718260692679371978634240964352522255340987890018623289252492320506901683118219407953718861409451426506350016430503106630372073477953071545536677710043848333317893272592841984004202286374197686708580946939508363951359430877653806976362805867600481994598154281482454796170777106078113942567422182646076506756144929049683241123578942611430134239925749362743851547671002726916712011319381734854918136573214536036157160921492004836835107421009044356465193259595966473274957897766240137660588342818003898687686727106842710177420753369869401967846005144059121737382806195543589149412320737120292260940673668276011143830370236788967897161325687782035357877628822256450568897670329494804845053787261459502869057787573610793100190839845593007283125840475781509210492011967715742116026051355719217190972546643640900425921222355401430031412336023946019467988382925697957389628470403231645060824920197753490565310647482930938285201012183632875968411681887530736745735971520164333686847289409026635028714525664394984804740080841614085769688858035561717040131643269691693080856246516485920387403209462084884583729598878442429366460983810676313252772308592998594346846476158665253200277075079522534364057178500462156578789264473983112031385115168615108059641936813191916703472)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [124239058379833143089262862246428638305483884206106,372358007887384040822151256,302259202175828143478118490,3116836226643400812,15254085524411730148436741188130927,2505856628727101341877794117843,309512757039468324679850201,116242749781,27748564899480122982871284213553575,297428959602000800630118826,1125551385754123657094606488380885407597321533097548209,249904681062567998901591993834160822707,48111000214426741709236,2047355393377533741295821723348034494667189,706458111140656728678794174919597931259983087016253883,64474616915991932552030775886037522878,25963980097068735287746914843367873,3060342538067312797528396536260,1267796893092868020350610971078,3927352205827086791,92083558857,18256367485955687388169717814434258,706458112077315253594361398211166607436317359580813779,702421235050549459210682821827943744543192,30831451533064366591316355276741082,101211412955,64474616915991932552066811280126253532,833110269578579949490283987792718891456994,90623004139838571197014600403600624207855142705642,2756530648965323244,7510233974564475592834681570128877955006695477882834835368547763397943609151643380403688536578559]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5713961780733138307168601091002956799130287336361508604304889138872510371509301336734941603198426728495644135581390985898784391677306911095418461275847081552182153086734444978049741765672014123318808659106598478194215069241692912266052774313394408125798066508762260113613439682949258777511504767298603112425505715586825450530329638872148755533388219914760130725877132276239627588099116130988775295875762315324704634547772826618413990587026155609289433428601055037579009774649196951319890446032623245237840316347883239119550399789637903548865968781255825446095399103972440705246280069512224786684275759859949744797274573950920808200718207072230474987005477762182312933542344598811064406692827921502587919561439802246162507445382624922083375058353230565000143801210676318711838387954237110506845258539212639314563208160546397168773657466712394514487678471315371155341948527266482586656594285408231807726607491753474279164502557219335548158302454773250932604653363265627753139908905791633240949409369902465264860045814418572039066058433826687660810201250805168484272034621392093549261768543443399480587017731041794797857569403388657938737251243266136072354188884349945721223781028199081803194480692059062731880688808805302842772383682912538075818343506507672034654599204198557908203276791409355476950684825893706770412548363043880771822785418167229891021880131453292630136333783040507449270958039748099456791096491331222200708458370732317177059263292189691783148653318526575619065623630226817041456680852951296956634338015170155825439482575873385882233967590841822152221166185345830299262832940490273662649167341355991206718247882261293056629211934920653939868374426607078888582999268140122673113983108826406172186821714889789986716776328860516389579848844505208978858483862601891503476358289077291763231500161835005302137879991061094873426289004076394272249801632878823555606651754497893885772062474917408849820112242035448531467086432487733372190650325642068737130557228706277290610135263109544918630670346468205457465710670218280224284525604534043675443242728811983412188578627370173341377231272814504632473568257775174046888664509638402323990613365506596457104200275240420330818354129019880172303762173868531726640804183252439340269354177620769204759057215555457883267621393590717745350398547224705406272511376725607820343649509991626053590073117560985248253811891016054394615418303540884064654180977607687485387093407054238630940797767835808378217637360509049087704036592748492955388093604688172934206992526425229667280387213671427440517142385427194283393155182647264761150930034708477709537344787565838477538301915842472079431372348228103246037844456613745540615309477050446442516222902398191608258895056949346059035411231581894682548127162980854752639000305750445444468345964879059988107476165738363191036396658635976109526396960920134870344677235808527184164470524944)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1731562723456584697078994972912877554047589,305890997743625403919833705,86237562395099698325038155500220313224353050434173,143573987109859426045422714321969093247,3763492480381030438517520341633,30830500659705648536647471449643650,2060180081139792081243101993623,27499590795084429270270848084980117630224323046592962257557815729641364140,261158676040228097951570605,32142610971985677075200741785530478077488288376267789298178841,87787281189,123321060204446070283442983,126947837663289957807561512,2828579462211574590,15659882298307534504259040665017154,7552904343683194910321354850561426677864555289470143437639,82219102154382371886703177114598433774484549409608,86238632934318390408903704398574012395680300931915,93546141338791507776546413824187510127586949372791,24849198853471269817957793268905948091735651571349415497794591296148085633,2466248598445702049876606229379,706458111140624058909137806902295055552083334397074402,43392060086035672709960846310708157910112032672333877041470446,3181629174480024879794039449635505698369156962546147701913671795121151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 576928766932850697792516990451334103012346067298051647857552271809981685303737865945704503862832497210448808544893364713838477765954829853212105868710387870580786882091777902751687206738178067694227535700643162188169703494367466837482451295528797701581312019259691902247664493883034650896988602535537151980875058398867205493206550033552047431515394485887968029203448574833364349902570401818066983418236375637491463830783365613664558118149917603580791258707336030202464604956543208055608733761156302188857362555289802238379815874169940021976309034667793961091658993736940910537651733876552098476809730364982234826532920386189755650040625195017207464868990278712162185140838667043545096420247026278494216770161387728454218699441320925625604907825235027246548404512872167650483273893793344485582039642458843481274248562670834913206705606928098515753700553996905769685844803545426668790177275348619730471361930876114429979777276379580530210576877779447615009106057588342058705859395453970322764334044774198058545158461399001290709519729655535001678224962546649644766750420733959786381774319443290652844089491230750802841631690598749463861083039438406275372445460980828199318846559125863189370164511898363853824936991916880485551011178266954752644777494008140056584104895342491964823793885898120744458677226426131532154681428815486794971999143175813559089481940437821496732372279122876750056349388645568867203304197145550932860969102915251486959923566872415791937327788549807126304612974105933740459922183143441838568416896537650816994753228598756093207691538268029775701634716682083433529608308879147839763713468761562009599631524886043751374630007487928499035780226729552185261156022028441259805841184685129786296164128614062006260835225242620678919681109330263312943791787520684105132723174714651935932722598777243494436945167319073291362268150354955110621936833648987683740499325329023253470773742659456521102579047412570553294576460444396464226668378279881421057697568383111969186771504172682484372411101921197060435048255954532346107640956822795502749675123390752359922835884183138356205441086876719662307878643919491033771083334828773445459097020777315089361235658987888640223515707807087771325175795269465981848676292131709053702267844532457713221451731685241244752443989408438893619427522349269017274772798483432408272071865807032109480173833431506110179894413903704523141004504841696211228715510591699678651107961295096494529654358724081708796767021494064160667637210945177604258522183575591034261914512781705607119947584416416011399985436244116120455163692804170686257324036066565078159518514150897767208959616034505938638980055175909363653789049632872442010031672000735755983818285028845416019011025031605216891373118435968087021376657537645573844637108145223329428685018343914572202868882953501982575497036185561085791748268120621532)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [103893998651,77586734140,116061749163933394472016958,195422122309592284486144733910199034828337246706067560354951621190599722933333,11348734948735176421827504913845602852064197516469134499472869533498767421453383218198080439983217,86237562395095710316056861194127814389646479236291,8730112364581659410621459530996712753894181906532100873418,2060125676673734061543484955852,2069142770024421090913625308029947656936654,252580904514252299758393895815964400850,1938474340153017067907922040321053486095572,102284041429,3525793482629349026009961340118,37929965000122960911575,3260942620772146392,696981374102832885625458337764297018186969,696978715159736629234064565714914112052443,696978715159825760916893113094706848996572,305894982708713084797328606,1911609144309572012054997769440,27499873874521421931678894793675187310279285760037746252343411384053800194,706455187825138964325495367369133724770497508242234661,2139420335421424096917827362087,3070322219674024808780246228264,388382266916722720191824368622071214857725520538026015760008387893,47409601356113840511197690354312837522039015787751385042427376,5296948184504209214141207699803199420485270276166275177983]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 642063758611420955789681399197141436812297948291450889675751214443689399465539640787271113875995729941073423224750826124018718054662318815228604735216292885556854604814083712176791018275299151717565045744718642538570191007468957622966720234770834746777968499664824607328564739200904846767122803844121461063954088680632210044584076289465798272091259815253572260630104961315859350272046949455598372900066702776674788418871914994868112867593446812592016812351466217666381670995813409384718664830571462827125257130751702165953523879911843764333823119417488664375654558299397269907057792434516580177148365112130447294821979244047326872438533061031994530296429007095600126804997854678256347217413528569401255334677716144599942149596270724490079488800207102928078813308731930583510181680108321541474693756595349907319819908903430186486745091981748130445786349479517387705360987466220580269140788464701299253773739966981894355241679913974405972888482863823606175922043813577348635790028303610112614465459591103028696553650241106632393845290576099060991534116435119306779698820681298065729777061240005638231347001223362989612150090059733296820769122999578429025779520590251501993703837905939939193517033323607507217429214033441302159060427176743300209356271897332069811420379484180810282761306381448300420717591597024333115317318928702292452736187564276076234510918496790481983294005834208864776064146053345874053284349110031619344964457520814479981835722189420873448590225264280526863099504591729669366509301426726700795840240477879602115826157998632951629128014582906964097539506376742862659598839148979926610289339879279316212711842362346919242795094984365560305178335845588121374425103523224308664435330001690583200401373404707319229483080518998267306323775886738613129650673805781192926082764579252743910909176377692923151518285744284733791873278364666181686809823471223429644323632918593302501163747534159525226534048977726156528454008793446201310706842564179443709073384608285503132419151502030558313294365898583391780638427490328386923880870467512394074055413749004670545633384610220986561300646275132702852855709771758968926307651542589138009325503264565324347858535240332202026275516020807194880628440145131466914680259255461336552800093260922273097293475977687697435947776071385732146093863606602312567175768433077672355609152678255069309481346703347920748481104415047376895453381317663894767804831471384497193666416252084041466771620068451521753195431601191930927429495091501454693126984444060305623067173006859302771300347774093772429240120675897535283648999864598735913366755182584119894886735792189448114236963811088535352663519349615031310200204760705009945017766089064415646999333345658954397256193938001262250104484135780921762316717559717452595328010996655828969951073595018812385011156418196168481415232702910197689)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2179039251644037018878027898384,85080409377227022490488878101558861344,27586305620232762796309869310385826,4539771377277378211,409775835177861431869816998475487236917969893162189916229922856624,1017763808619689666817993681588370426382058939235311290,61872902080653318078744674417942293166737218955784781453467326,68501521513221652965355268048849588902141306305138801899085505,3367308141019678094922330283722,124237675684624855792586653346815545961367978254030,848831030238927,9220166714195894597783547931938997660445094653968848264916,2139420333945648542224044269270,85080734083956032764054125557593022169,10527046190807581825690530238727567215931072324,301046291355035431272226637,16308572740095227124945018983587687,94768897896,3050424506805154581182138687360,124604121693063309780678353421684562928381725384589,128285431259250336410059529085682851727,2069121502376488532259658396724028643090321,6106198629955897389970753496630799454908624420286822490012,696981373615926292446557195837770306822046,547623095967647,90988513424448469603773232129599550634977696030657,90989004040842838169947987387868784508432359268331,78433863720403438731598630887294115821,148218495976265798186638821512268357614,3724005336778040008708385939439,3050424501049752415786249101296,3486349858879638770806099550193,299836184763444992821567477,1355818550533371341238240167972402591834111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 660092982957363680329436943549961820450713749562361907628727553744521051950524618266352263676170489743254305130770982846012133654242024229741709383553576416777271750779190262326493388725237210240335320728422173063622103459265260861004561841923231719234991662701117268468139549013029352009553002655593562188643515113104126510854819104053697906323304208532083138458917416859227212320040236025366083254965446905208695667362781239359277635566575131978855771761660541700641690785357556216151034907686311874749767355377741021195246903572867203345490424059617346197881325163466263002854993505252319493850479000488060396847637384757770999541502248259473366766502647650040986999449142596456440213118296346277473459979331025271741281234206575883238567311731007783034962438294210943475810568864201973182237015649131510028000271162076934402032220808606564597147651320745608425501279041053920888156393175163858491586742952713499173788111101595621271171411477978879611353111820611900539728828956280903303140416154215872630312849402183313205061320732964213580603086847742182826251074982130567527316654283634602007157792615221042108657218874458650799674119528874707511101407407541786381996971367005632430191843665332108729472484223564072286478304046091653384236522675305082819099409890850420779067889179612594368649711912443814789351466179874268552788307792921632270780109125910442051864656726927666508535591901962443002222431354814787182896231930580959206689560238109519460398001064679713213199040444678383831078174557375733991617306161206833988828493091068678016267883794997697371246492580250883257397937285883031342390399614173275546683718079444410868815711130948288342486796439706686270895644596837884584159182825484277658749277543039242394498572796013136134342954341629446453732377563331492154568209957649158682814992968446632788857286183914919592412570787308362028697359583549540679468714022817500628544865650980951985543753938201468358794246721093867214917417640150785063610240323875509648415246275681379026615372853182828082237910380866245965532812026975598358080831875480497056084332705535193940618363346375979749434814803173208102629682197855993471910044061260587327761533113765096368188821124444088036613998797326367310531645320817391653569393176465726342447108296456110644390745483271456276363366330153106584619850263895673614782432268368808365116163681323436876549417391670526442959346334950856049274182502785556387766071229424336033818627357976338149943800503311468309456033998992523803592721880972847277896621065812972194366395145192628301833496731615725402114444730985113015364217458992714947017349888698280908305736189185261524185348053718787631931924313417488671262037337375144411625663466094786433343489931742720659857984935368812894461939563181583454903231705542881828314155544061711537758839298929661746334844298120439080733418975164353)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [424454711451663,2466273988249313421886431698960,1285039818213816140831363338324202146144417,2828597056546414754,354084893532324,26064027469374707052921394629688237541891340476641769683210075809356849385,18255842523206668091887490916819182,130083681978014916361472442862212772382078712029423,1911609144309572031850237337841,301050128710203330052006184,11106636888903509306117155723375535875317965102,3405119383647625519,2505892906980809614469024882992,110338154874,25152099518877025883517150947385726,70525840083318986578441534602953101492107021525402,10527116969539901380890930620645913023719055797,122967302034352671436524278845081788865,15879486429818457948312533248408059456838050243,27585315118283906760632952316109253,10385792149421420763507960182350279,646600120624892948404996701135900451993021038283334105,2535534550886862565075661627869,112911037995310354281899127650881467891397134262761,673538518447282549414626915657881277694124794051174900,28883389355890008649965688071528949,8729860939531985997287461085665900631033691321552390463997,18256347682542279993746030242341375]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3563436326720976794855227741847183400824254165364652542335589200563242244658970278593208432451680391037032792138760938308481176606117394579804578497572207948005376663711592526227954780145341476869789711950879825476389399548282787633244734544008766194317858779554296664443847139256061075275872525156232261322515464819528211898356461732162436004059890344176167538522965278959785215875206433300351564727866085588443414203083051939141389997755778577104696639476731419356296278911894606985623158745725026706129744931702451355415996934650741069517122915275352972820911251246411875879230228847307194894475940000315750992277745222352912068969055038249200134231836571069920501753232459063599944581189524798269176296080593958286714865685174867936068334916178998542759479294324470092847548119065460041457383964032982572812212496846298985219972564501190949036464795908809195773358204010910164771219636039851508348920174329077299992188592256245064421252762244336264092751893045156745441783252602971882980870980565518094459325445439827081034895244214692771857217476967284624504605310902882596473318348478002970803966151149881803144435652629991078465596384294481692965857389926018542214958139199123593565795734120329847975776352703089029667992040669377518297972369106792753915361516693061235506689715576080316200414775394181769935737164621588448882398105465550885199394736704496694700517242012612456267081342761455532544902727188019190920412211485302345064704668147604439360445897886447360914953617005840849955347971529339378102488447497376928742475219137501368823248115095303075916682379095589263987326570672779993511251316836355468248068570594390798057332970978606220340739298127589371308921953110593372758397274233632779345807712708527415776020480515729027414763142965042610476283023822119754095564583684439826871908203110690512448794300690091114091509576773842739247682863901418513033325799034781194235198856596341505782911696050713376023303098864738201138520864491222881386352352344477425177275209793374536394601588010246431258997898690450670935787686199323886578067286739672670766706393493510037013920960339617720436778469886866424444417794145340509816777398060196259726771292806881580227704663971283615656406569779458384805074358547384795711803918766101586665862461603810129079480267741901303805281658008595154584182910771818579219748001919237606692009588382766890778558406305213684976595825284623515996404357772368267329795486175484076536001409222659371284165033384887324907720715546030391238689805474031887147765018690573810477971584735384383391766172781496971042258829039594414511962861865299346620001206430267590078995526522185829861530917099304714122710129587511749735534538923883531521741965717572266379006068128775646099041386298704359642875504136821931277750049202173302985529631443381913527240300950286938070635135099709426124402406575568949418770585943180875523415885029)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [114096775682,95841591811,3260942620772147716,1285015226603428425210703817702375306732240,33913218945529822276062633328779988,302259497341747719458071261,1862103543383396468003066148295125013897966,128623251141199017243758024497551322524822614713082,30830530399284500837729461193286395,2535534550296296488132784038654,77376122936265260881421056,15701124026355093512363708243622823736145093384,1862083604882280523739175847669665714676490,4745360381017004949019720846663302394924892859153904789189321730564892,745381921102383075815917746366545576817117680508249078,206907230191498585468752123607364754949625608341413478663933766543665308752341470166688767]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2813114176622037066866943142664708669017236838386481427386953562891438484987271685243518848422339633577619031586434915203559336953007130642566220363904228800364798192811769329844368606777865006216867458987016055243483367326248216563841828003659484828418790429687004477781562304950516981984514662682763662766503933849939008804426878124966760723609059718808037142983038889798624308155404413632231542266187677108101200968364562640320439675735938241587937155283743723150484988964667545228754080028701350503550518526065306920763654110245074248508952851753087008308880366379257536497012650111522083690837843321192413157694820655983371715708481369893232731730264380695319770315303326735489113293635857214063494453787606765138217735665139089252930305159253588167480556169051613383134687206412531850296778005774740362575861508210897046972112785332450836642869637783401482861959613376579232078673945762369243018229047383643452775299253916397299824625276287894669792747061159071549893969361675460864318398836849876680143147983927730012299514268932993258730883538718729318175210629720681380493438324069449242841952333677589957218312629734438676218337852900449911504869555725490907368924129375657946776540278384465287782790589780382259346329651608989038334332831803512755656261653253717597607482590048155141922804111147454244697330804100858688748288081907349808667429521767489678350928656359104887802834326964235713881722173366424010848797071809179864867070257407094398191348182101348616454539247665283650935562136578158248239218115358887643818199848035360667255798764813143225210914873440861176727807728506366582775090141986216502726344609123017028733888926222714385803500497309455233668367356435574296435821090173525479124863270008469709558766970838627326151389459517486218760801867114416756560733763697410600381755797730857183050548768129107965140316485326287206684598801668771334233406201936870229014067160103450360815761320611849523135682279313152309396158154201461819699952777624033997127280894199290979631233998254059770285619289739177728810151304903838788083125067512876429033583159112077746826491549468330456656146534748785015696626912010854425286291890400041940562644192557575593272679041393871881286186726694282174754210143932016171235522027549537566526114353081781521329760004527149091765878139984187527770234982298521238297340651849197273824300669554207197103415524341881124001660607354633730966768685330616515424027345094006352900694753100961746119561480067964241199378178576630797798123773940631146807223466303453952274736491645142337551416779481082736663814252364912359568581742477116236872532844745296016802325592884201135060712735484528057404523435136738802142561434660866293216534467315858383892173894435990156625886268228534839837191091328994920497497887571313263020069222118382503933)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [170824621822420420857765284842412712983,305891439258179782158492702,420053980292245,265991427100954323351086252,16950243347468194056277169904536268709170914478,156862210278738821436637285400285717811,454573966370951908428522804,20121111073482033833213905880098101,47409208998344359072684684236385645283239555581801506552816985,719088658163034,3181578159017467818175962544690160048080604644868205450326620812879221,264782796933714012697175415,264782796933714012692948344,26063703982927001931538698687255908548144644604886528226380615762802517458,2783011322809391203016956847574,301058541308290038167741911,2466248596231570321483916158426,109798991323,899408565118428,807049588385245,168167544737598028587369084309745051106,2466248596231732453269524751846,4929083405645025637707431132536243157632328719610088662525,58588750848293767030271]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1720789408010493855829616020832653637868071591460918163115425212969880818299003369856818816181151220686272120672184880036686874991597553588749486315703003202552039789483098318977183874886264484499165040135110376028610058701838255610737073636963142512626788099779882976441882349102569055554262395029942270037687530361355577439603164432437677753593265203242030143655256996437715168418757691783060516541629106879860401620041953240467432843984641732368031910602873183910684600048919632344349130042896173650871555680273064757479535457800663199718980803644903603555938666806228978727243578297967571658826805256359060190757149294871630776832523535372312972161134105042893782423108429114422153634880480667913464035644469408487636946969177413062762216292867569215073898750583723675894025689236944298699338636099432905504699282236969679921874381063088549783099187924716848905455428335150131326531221666011530561660905475217896822621298022963701852550351508759911243649828996009124144491361022794769679671546467728673187253836220295112581950415428355270559748268158101463936131665522420306365880499781507216831954628865176171571306648057857217065048136905956954077365383587976421767586050021863205973403616903963192779049996653308581184397666048143065774519892577154846624775126762725224248939980780651319027071550265141908778676500377262455889400947078272955146842746339855510423863447956058278653320795603450775285816479529400101069202531061297904790194620559726308758601121090671703970663819220416540962416196945850487253360079662224445129326939838697757794982206325655217306500526546954974492237047427103968201569837966252156217843262778729923267844215908533200309476469824274362694762235697550732993849881332419266838990225813276254669476672606355841307576193683180959102747947236918580359780439848131185851669746142309439221314499105034761696445569980908548267045311692753079435295214832110638927220547997050047509140639239511350406559245793997079752366563173068824248592355451668305871386558410951750213413716431844752586040407530012512674091107681208044171429191555220080221882116377994588636068404244754577594465441635160358961479303880901170548706983366492252909498970699382057930006102472923376086681008398634699082699490759128631271836779750509990977546187109397417827327581744653225308764892411428992410251399280431171442200452269889636924934649848255491529437754442299076536111859689143514752610366841745627058976185913298672623775029933091909306704851295688855961098619931211104145485819110410084311849829872180337255310844113566280662992964254714237517171934394393022978876063272588329075490286283453622602204559309307650392673121767379821868176484425814058048539210188467643149349894105006121707183511875356562932820273530763139295149851462070334026416511960242117391533109251929900327510535956812647342950219066610075813137090876)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [409051884005055,305894982708748269169419998,24989741192332542303904582723053282,2169104299258444046903465125603,379621155220089734597256934,264783239637548587123910375,264783239565479992329316072,15659882301934459951448286034929450,1285047128967753285756901800255781060388790,4505278706827952966782394432540668406237112253,5787343763330081754270900861444911316942106568567893960667,79197349853,6081295530277689520181831168938090688098994089629139347440,8519255838524573899576574707509233,309522350427347334933129202,2254187264669560871310519454097521787938813,124969809198498594873031860692033966419240795973631]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 59766254515996247067098334599255403755214098993900183676197019305290879213522935935409640725497767831436955677891706181165248871785635655825932349246991392503112922761222487626569356140852738180660088247629597395721673064811140101238404983961434619438251525244291028833011964838761142047008755602671978508209261952179161380397349679454457382648055838265251286316810997505516776315500889394743815795706356963798373514340343024535771828298001650701044317396362167087810049763301088591110246077153573287557764403281972594015466186465307545736936815027857837354563135954213598230412528046956569726822216757453121127402487703321993262306767062144588509470366649569766697218177770264183991214863258788119209007663111262376885619746370404649393038354522271590028785140008857481118127532913845077673230588850543941114562469973713097325342812051752604107683203396378429033672032259182295369880199272266243864757045277852964512085328948167845247435393462990900345315905710453279835786764098362918233816038731136991565229303502313662343960732907095499934016516180104185307906464479842358275344547644587610230364211235545781688384067515389677398179331751837268299776142619183383501842404958679681272488896581536774906243514148772332539250197446297690676423802833764957245217886667048912332107604412436924828421611811242289964303207898897920068693342353844187322796593382754643361571539100814105931153111898919583852768462255981541882668173410764499882057505099681249147515067662996968063334216106443915735498027058159696320477117908219501886493838627219541409314456954463292300674294886847940057153811283180291538112473253394465339089294065149214441828688260266337310807674919685506197216237565718141173566236562577328159362148735275400375889614634794752427342952493526419153457773712032092638634258439807323160754378431331418966426921163123013207741438529695988444747260686514525123311687210493118891065707064094569104805353789774871126532628911084005915845181975216811641915016297456257900831356890813867613791960159164687364366642821076552386549618299849287246872955258005242066777205923036714083078108158455711137647880515126513268878709035016020721364960963729527305670735674043975586742889733938348872919640926270037190022867468325334691409442527556624641673260698006107622639108795012866044580926681169696376681357889076510353279832626786251125544169756648451361632302870472735616752872876431721996966439266575930135616621251226681585783566190467203641464638723131825727470352350575668411038513645883920270546185437511997258416086125272457972293707676914177246870550928962199664815424979744636280020435005783513501297063132612566699841392599912422309130892752830870501755213124092899569731183601312571779431356242574497802375723464853684248851244330391373)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8386453215155981085496098993965037461693352069630987347977,67133884223749324068188605028556744773,301053965957243035391928395,4558058486882969676,152341183463883870201981005,3387146615047827863366995224723,15255103661925854578414432041372850054903834778,3477168184813299867,424454711584966,4732897037650101888054693582643945489042444373572912294117,4060585995976298829747197257984,3387146615343029811741876496641,156866266869598275227835539041665853711,47409944691992620359330090984492543810519775547930251593656667,305894982708748277760403805,205376111180566860277685835362585946467,124238746169395045530858444117418966957857677388137,80426164161795070421913041599139031402,2228552019429590234122930760050,2535602259292608720450916493731,2535607087173909205774525966757,128285431259261213789804069855517616555,68500467033577110596706300519667116720326251337890482145077682,38771892532429633373522592428101847115423741830592683922041269,412252559934666803587459510,61151628056168058066802814175645673911,5272386352041275264996394784275336444255776811043173050849,8337482205538481629050116499415985792808903347763304606202,508504099601248589151964298068353757125901719382771165996570520061,301054261105148210985183743]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12479944518691777979850160951614260612500333988994279290002969999916253019714108537115051127272767597760111577705127587083430312892288106154749997306290588696229228268017399663586944281247182275913674664961805779987592439468886972176953181491300228800504323107203327823766680951129752367778514080634932544163785505692514333761749194963485395136012043995554933627009081035547646107579082959596115140222126034936010989447295278920704223229133471750026383769275068355438376380118082217518180850361367527820532170971684416464854026593818976399396334361387694151174464087630863951489017423725621054938124081316195644765443964692187653934037255106281287302147372589491032120932499780383442468278635094594268053635836962849681179037253962388014886931509741977950727965381921179089981485191306287936818274741505940060641109704893415622104845193373714282724034452811350968303758705439644820236544365077826012178862490695488447722441915001431162861597462716213005143344718224072924861645487733705744319292023774383567506900531753040703049913145379230385623490358011941555871544283059152895116697171330724051335332932041848830150305146290894461643542846501592340152223851902009085887771620125322623292436938146225660947382640890535607055414822717889446824241141175137825111054274371273951591027118262156235679414219879410379988774351256145608672962217055671960455506332627155786040733552730907098771898094846245916199647253998094640747537317486316650093307360282911761418409861448331209772516481653347767468980889698394906184998977398816690375754123367160471418141582521863603316297373948210773353400971377773162271095096078203120487783272618077059393056628626559340502650252168973738645645856763142961649010803482079560344772813413779501625651583131952407018833192067275464339353282420116379391196463350438836363265358607983163249243581917600269789049332365140453354459595457255402760833222183775530039090644034406252278603971354671755857293059531013877965647086719699463677957590745031509861757215268767791850039810148948259844676997800185059194056785740014280046635343372650850836687573545047125739414099578933024557998467890719867775695060041845333686586070166920792213031636733646919189069377817977484564610851529428200369718593325357737617631707627679707313390829332290789134734000331320626102328621989007790418518240154132075024144751982962555825386513852291303002517330266213233607076103794768618547280658761910330862053828017270410107550881959155596255772870542349987241881166648521066939816418683377593973041452318965920949280687282003672010358867045609090532114837954689413154982199003517161061947995875986393956442640865562051528911909447999674466533750254939986903450238770687950347571964282146979088698274293931166898970388017817471641249707166723258245124397336365254635469245096804410656649555672275373720776407862564328051633754639278229350134286804330243913)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [5787346764159032336707954161923844940399122955792845941339,3525801946881099899862286215822,2069153403848387370242970009958240874539663,3495195780149553843,30831491156825294421747207325493968,19148724180245613153728189690686178,1285029185688033014861544128464535108627295,2505862680293238163808900164448,648719913986915,301054261321358380522318694,1904770845220646731698273518896088210620365452104732058803219703927524475162733431,593778960771960,305891440375397983847492475,2612397857966009212,1285033837986018262067099291789246089833415,1593491855377585509448405415322494802003810789256327790113450170891260289018538988,46449402361181431420668078912534119615709541570603472459941503682398086372639747442746403133230994749797763263487]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 37485687080466966774455990920745346717520970669680202439178415649227294221586129690601297063766555888615140932026566821056244891999138194838752336955917313172363644419268066101081943040053473008014562529893589356691436614203685407699481474856737312809005191353654008545465092725001040139311071434640664423482011775279495018998032273710577296123409777732293967533291964324784012971675972632573303975954796774709209986733553507978369245151891736820809786911151114829728279599442217544157747358939016481599500220848548250802286969756906553416695325746686126344668605845087577539396222549790192856349011519469446666774788996208222568074066263519651741424699565455387301877550159069873262697000102415960262835249527252121274195472198243139000092662184777511335293445697509332963232992811213804462753628839804418868354395250658322720053492201095637779847735395523769250305391113681777929679993221682575539363931717851290964094590064165876141685466116132501481028477992391672414506569621254402662316879179589410042251019107839987418980400284473924659446344299813198272024290546790564802459265863108498345121260123553239461997694496486653186965007986940168626137351011296116613961035183247819777127064488822424355022510144120463773650446960493706011552967597321435095885538849739440827368065251939801489711453818464704077206082690636317511239637383596294010514112243729006956971670582651857577390046177685741244996296604092647790382579606183143891839949184584727060555511465147532146266637552559694663879150710683071988859862119466010650404027249841951350057210420030600603387242688005351921463367750793371067581917299505492420314635381826582984942656456856407036173873677876080252533836019936263062584933422550721937853309218865689258060288384277458942449073182349383229246772567469659716530620243089563774824930974266633780338527888532135114487953706165233998583453359889546220729386514086760710814819170813303211510522683552339692279473381104353782163675245472864852374071559451579606435678923009055992383871201657923864173781798770292972446922093090505583882563013641624383335953036960343494655102865605938968537548253081121370448250910503619410355808818248255492260294440593351727227204604035056389944852130609270126822681503786359568560066762988881171968545077238734925245927013644623732465841335546553571583862287185675220301453049063439333189486044822066644945333467759546126077888166959904501566999797238205637532370418138146155325861470584176705747610921363120002544376027981668684351156966050942816852689449478265337223313405054574345221025012323003615070439275843850591090200348459244022382341197951404681650892206717054473702107776108439287292574329396950026168730415460004570352490154051815099990179154972101331041173047127321471937269212812267713434394317830313878060355674254805121900541)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [18256367490792277119308428443757626,301054261105148214207884395,20609434051425413231969561389771921,2297850062753575552765051284667,2069153403848387370242970010011019580157118,890612472098090,673538519160683151923443595373158019979692792129137974,2228552019430148689280335785277,3723878398533872666537685200191,2476107382895948135557701152067,17526131408326701844905698900716872,3405119358683131210,19148219023323572183613286698364400,3333066186584501745,47409208983374563176913577706178426915667139451282679801228798,27585315141255268490995351574687231]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 86962630699980176708301379771504959014812759405770655439488440859932335873375584197734261140974332675635649001753783985086019169308637494747880222191894264558336350769991952747833972859327568905353933912653013042272718648021463863970957722920449282690703612868556282152999683837756181946503843285836911914487133783744178084280104166161121614629224974977251227749318295445825059997866845167526931578722505558260959539645232464655502251911742772168821590599996186507254213475184203221811127411458265367430453517053371397641637082795482311257505140399879486199248373791213498808944752914910168713353175778584712066242992142637826506585590498740523392430177093648606961701827840985957788451886860388861031961515749497608382610739752576992295521629956172787927454572069744890461902751781118837214192877478251570887105954225047672243453830776395854495510607069777473558083223629511760793963438878440848173440196923555289209832531696381520755921644050423557843074776200988096616177268470704560387994003247086447092312331722526018512109218940990183378825672855463679337139458429555833821996885201707784348749949149405079543110800590698370847075217518296434739468505854740757742536951894910973488198404991802805327499915303608508803160883926133149610055151118227719515120999866679316311246434168145206781589892028176425048795062984774202192407943010762809330674883583270260637561593657731945610578852421933674807117303628462771754447009344774598342665329226616173656914807492279894934712098098363870561593501896401333536575289495484431928590968344681197200664977641391798684722470812133911664744154315744473298767596647165551172198973004000830646122699942253351335112127703042224196883907760455653508780664878724595758353227204396024364029063448578704437259004131977369975315709381300526669121252969080977805105367932837327447841063000067872391281796497539995846162771589534377584541343014807138470744021878200359750494484949615608321844759067506596948860277665160358062380051874998888248171232678387593348564829072892339711218272647521707965686450031937017004571283681899088314349472298664807550134390435959366493728705623098449846567326267588647104286694366787849219637182185095924572325686330003352357975544882652730652489688883705072470425535432307341144681530244258081717010370682340205725248097217008521054425934234683280105132506853588907386815923202190381917332383015263938812744266405280400427318371683963197682312508370176222683083709137954068059775573775601393756318313841590427685237219585907409539939645152859448845270145192216969730574601830409750094110928830921822850240628178555389198960900809569975245382525470563189354088508515764118317213886957406349425184671576298791758882269316829729571868649534253984733627472029766320961327686629074655618412659964949825302207808137489044296230495611301342)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3367348039704012264768180727297,706458112077315246944002064051424954084792848147983940,1851306234759358400593474236483269607173707,3050424500311774540058531081804,278652987461972535015244302380186680498335782330257902866499087664726474894934,47409871132204831116622592365394601474662676191474643682635426,50021243482946796779723478245558451801926168134948586053578422,61872411649162840330351719679756865047702645544166573487042241,3356895160509392583912053746759362338788900064617661171194321678511817,2535523667750022226142681247435,50021464213199651430020391063993677921128626369430691173248738,37783417958417406111460,168163001309474873207848530172693589738,4732897037650101730166332083498622736678945256954512682732,4090301396164705704361229627118,50021733884517050487807819206536108215811422094969824090435347,4597080684793141528739669008868634439078625124551904967877847001870149,745381920522563697991771191809092525401281954041737085,1911606726310340855394103799678,2535528505667036074293287661443,1001871713568108247358758692582211449008025,577725756806201764680850523271499259617009618219839397,2535534550886862565073241911206,9391292867701036820774033344397782247526229585461406418913310133009398556551220369966605332682897962002411674272144703199769217684402746938072674303]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 33019602979667044689516444189546923291272868210108041930153739094458127746031748219987071993023577310878025556635298553008799488044055382264584887595321536962491970625694055098590363723869376165590021940618430734552867963867103165746206173159522769722347686168014014799140652950148561870846306207096747694565754668499850257249533476695723794157535231913699034579813157741461772889472856736797143847692861339883140848788540764532159843166663691043282607456080031879108386989322886581601406359932325904179801535802381918091065098909699640191670364298152499336842779444991244091239214586220549937499288810179638163369201575593572047510753187131790467958283024985378375713704155190885795745711192753813339694244033419971035973516945329251258565737296827513612794838381612564749344638095538278673654503045478018751360812433898504555815499019103694991980118159552467410194414102115255047337430771200628793917598264363542354430614549302981552426443158054031861188986237312576469691276540735468833479891429374460335257196955360593162886444678735528405907971870269525960487033006598651092735597902600692515734401622484070524965318810616043331247245677592009900597225755069162534092889467649011007004678407958454774286460436426485747125058014069722000097439088066784805059309551840949689641913379851387357779761603770593603393708098460051270137964972483078761232552553336082616690922913359048322766549786534936216968461862482806751798066747500806247329632424027623482763962848279812117540555859513229612797396899359606357934299111510951631732709038510818757210834545266153369674347378566706234073697746751075671325261176522485134159822548362583555471784234293783322597022734749031733836501794869323530414764924783051883414538565576397880616171195895887625062624883474793657161885653718728066903947659945215906730672437223841397912506568800730540735275835904207551737115629146430397446417199142238789548467254675275832889473545794867614227499145895199028689142990098399817752398009613535193259614955015896023574346825402918808702919214072407155538913867434206220735596476475834154758962987191186005942127542379746510622802033150384862090565570193540113467106901343525755999302633742638921969492429798789529350892820314257866629935484978503096338813318224204907157444139094914291505314269685154057551082352937595975678017142487427214075093596189598447565433814458047354659913513357632987056835830460176354774871608528151627797816184823938547892004884218672081201885069879470959644036002023781197514025751934917829137013912529903723515333418835405459819059058449218748768621800265538025324756452866709261631820160187112777288285722752079848903286230291859438417084317281311482282654093712483795112866881456680259022576852249156990415917826399542492462698331726001563036506940510660)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [10527117001445267809458118485873156900102779099,3763488850061724641895154331868,95374088935556215675005851153355408189515354484969,340889143095530,3837403373075575019,3981650517579149548,3837403373075575021,301053965956981317797851378,3116838429963759859,205376111180566862639157307173560791289,1881896165367383631409548013819,1881896163891229703952548638973,10527116994132809951764751232042170391443190015,20284826347945104403980742148403458,22717259502746495952166607808377092,1393962082049917509345063213956010778702113,500504144766534733341012258,504130922225378620865130787,3050504298417934283138130391406,112910814682926818980105691183646163123843235393913,3464762920153382809383615714857313173405598897119232201840541745951131,82955776418,990979354837798185186373858031381460038054,301053965956963724537147849,309521760131528175302455754,50021733968338920652045677139859022819760283829085926989148667,3060342538067312797524101575164,3675159415805358589,16633358692429656426004377232617983]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2879882556820075357395139189448921769408441054789067021694550393132932172380672439770474920852821815446035787664477922538850032869457566963028275910692054817018180284428861648923074229542143589828202060950600956997143086718088827097496534047029297837509552491222986007242131360949764017510426296021042352442764828364157653878890355916999669750313251685357823648526052053855938400362879965120788174926006327350955112295797627426281068818916310996565233877715271523125875600088568077307794644686230811727470213559877538212299392572196670093868622593152961055406298835775281286548318392640610773440918128380059275768622680343662196503072874208530154578972850138378644964627708579448536820304541794708547868048363815821397969093810762558379869282432273538418615784335268066722786896496082545014827153552775683457690372603914347540532058375632391063494729636209747634635103143964027292045830431522654043379052292702697001157838603109538598620040955549965074161052338566702279332688256450084928978468801186342951288397921056061425237196366573064379128641294370109206499406577165273269329439128674468572301604260162288231496373243526201333537674185383292099566194321843800258141503884867576614666935250431438764820000400028399090732285343257405761404192857851810570978605695608068286295439517351924322690689288148011758569412628056277415944859827927496471980018704864252383134826854797146485762363591222919228537866992629184791686167277423067875004854929263790314248201698175893399279737152622487289633255422396025483120843523600045555179463774068346756618743864796382175809274346626478388184027696195217748038296569660257402674564073637710758327833390200008162679385221010321783606484457493631786447713213034312127022665663451983491368658854750919531780345302951000715801129594451469928845632223224948059847083864024732871302475115892373689454285858860277170532400578050703911533793817277493563492586985958015930129799316673100495673856880034734618046788074779001471478467107937223481671809030758325168627061069587350236258903543534826514015629440153218328493984267533717266684787490789696264188942786735453991348994701170033345622878135766837930041678742264156711907906790922585864956869535519530913058557631488373770335844201637420768706318901292644921702677130518716143564443814537229290854291958913091846322319562194357201972472133655886690497565658777926252004292926919484053393755405180685397256210533020307021190084226584098148806880170714210239059489458508201843713820563226021894206400724846348065288690748375802478034258190335876732797507144624505735985174764180491525159936683120729667569713786487600972691170052928423550073697236571587149741204562517921852436591983675484368400150337828577482462141695473058151443143893763108917815994864450539045262884566156561248346220014450411286831702168037712467548)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11107056157329448177262102141727637341949047439,302259202013680962824385168,2074566019273499508717020329301094371046037,1248238230894439125761324372547287327961019272219210392,3837403373075575449,9318626605574550857948623714416632442265049515816837886621,2254177295459998604946868653775115624002211,1035677429593853052940536809036984015412442313158898347,116066324010511269089522349,6302364052806284381769440767576443871793921667212964442885,3723874771756413842449961333511,2535607095586705433273790542669,3451289535065681849523094868173650568049309398777156571806366934676388,388381865182229612913803041059192040496728671569111371743165068201,388377846929860653158035206181585191005739101707007453251745526728,1393942805647602359794887476251837022483405,28272734665632647084634025714444354200404467179015169076375020251323216889,2535573240645683371664068326395,28272842538330009729733821345582045499432254281264374099418203167161234431]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 89288577767027169896039950264237351022746870001019706842969943976973529662658181715323455527571419919673112657589993202998627317578621997487275668302667379246112137527470383258926592434777447601948957224496137174678488210881033747848491441586699631543661773618543099963759061837111452443594695198426642382127272800910079967587265123242943149914440655205843137281089069476797181883821267000352607285209164646233327293991091401922229059666200762914514989515069092624913893340182770767013582961692477945246725024346906930123083836163382330638720434658855100312363233715353183118292776617786985692025610914639464338745554478938594907535506402519604639560310579788583270281794500100966129186100258555642415737330421757233767744113989535919671475069137994520487726508328509010059852129324226257141056837235477587650788660982368557409256923281605023896739861487765576380788551317565736527472453842444658154665569030222964098522382558530101445791467198510929512264418154536018889377242970100051727789965472306471065815722703268827788593859894077136283487005723191314574998868227196588166087281351516029009956637729195496997277962369122545684358379698551563749583984100829187691041141881655702826318385015041517739725694061631881427725848538998382501720411101300288863208793899043218456352385270883214802816098001306517722088060609977444883776460211300873226389072074411537824793355387002908234133791931153795294192015934031176447771891059293995764018692957467415731888856422801060665744305066120367188309349017479797009403413059929995565239135266962183966290571502286782563563605781574031871905592208212383291747407239370087016495267335685641529256322560206493657973442950658395707262724944581412284961850627779139673827380945468836172150859345798356765327096216502942020674226961395767827833965549163770357234408120702028824815559726528427268605361248756882356831628544639239666512592590143813052503436703863349380355768515918874497663089867463596733154364972336226555313219655640184335879551211217087307335505585761549839643324879297431510798331209497715675214462553445709660957834726876604286600932709694859895815953580107108700280837101584903929171907062100972037317943816523358752264742280157408388835038126728078828131413977403065364583024013344697566693650272769155274965527015992946665712678104103481809044757153543709258687040448901764952789812746872072502794714493648524027222475265857759831795298762229385211127649441867160314906072322891031279778867189815275933709701944253680010201674158785968036805064996652161532672476279734560551315810286808231229232184537805239381941259762251234738280058919277212200232177216800341073748626758401894886599118077327116988584032607370624500808715553094404921028401705713233009692205529284537759109392095600855243261472281200357189780234746582607359620969631729172)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1285048461197852777314441948753311970800670,579267624709469549984097838361321816070736787086313065873387959372,204721882053690035335603415049176757331,2535534550296548689711916790875,168163001349093792382283032612989482104,61872902080653317900159033767832328020636989346342790817789049,2786699487510815266432410501334804241136938633881961547664123634620156651864503468,115388857793167654346360879890215166295294284114667467075316340685287609308875625218796768981346858495]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2080939306563665192490560940488300507432316151786253337361805476769050991095879159350581481455512180232081212290320455147801147571744845220238008741213326173227248699955957555312967877666123162725606052706559369208381940535685123889003451223267555908436417461383703575859086024648476701416122855724887521461025739553571856683337461969031254851444660124433724816050852109455503873605714769787831750125203770146465072129147319402287548492040620128144919792143670404641244921966408501943394710256974956992642089758456240477473403503464169908786342205639117564957274043623354803488607962844292953283106908189722487091050855655459420307221319316329434588407508812246070459596894100764896674060411535400032251346866927934124042951579493028654561132157775243197561478446009155782809614473352330524188022742223056613794047629678585257263185483101097118088597646135476014528302956306866192004359541246164209336988744312397510093268045556473513788157145909825862301820068254894873806185159161680697572178289566643045793462503757013659513141969301711090119563493136144400151102881030282787117793832958972192328214017417096669173665730199799754428533475150437872574611343476380381769931124481252420533300654758943784571966096402630613704033844356714670290181637666083595018715423457283920780408263308735968500953156552004760980747573999679896927706735128858500172629789537085028567160978132921432434432231830660289353093759446902869939558802479686674745032152483389685439517582857952827898616625066222387860491926204171495229926295638921854124842192873803493752881436026100125200978076785229223035112091606874959195040936736050526568359719646365644480303122014131048498031107817778719247967889719855451794277635405862480376767185992154540266993392626690984653254144168880155289755656124534540773959592024386879447657219617658325864589244671113610379301898077833422986249913627194430576830019987236298759709551181506014538967303513074217623310966830650492005702843668265681249138454202134253783437504037550320194186094650812107586785407528269395802524310673663246445126332087554731537168120271902823522512544769456090376278441949424297099995617501563401091550364182207025046712583246502786146242204253360528911615901396586473643042755812770833709496993263777923813768775566220536485333787526218535752516390646729787363419674028648205354985921379080202288412978186616272295780669136725271006350387123577016260703648351841445428302656355239319413979971664615731848282303421908926970064663564132384036630179412673268838862956830253802489821011002652855011609174942637363453807824259553537400120023005877229024059727841276377542626916270212179833021163801621860290742959157919247563954673782581324980847971583332009679963871494035822588877511153584114401140719640984677019490046200837310973)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1285048462090278799875115447406991027385893,3763492480381300652296139322954,455773889440793453876885070,3387117599499919468162947167889,28558900489821015504082321543575188,1938453072910702956912580964302320869455510,3248636373645349568791164761753,658865095005653253226147265223776149845664,10527116980174617773192819605540614089392436950,102285489905,3773395996563116707419160852210,9724235673285715716816395162373579181653898999,24990394841607100896449918491309817,128285430684726461537696331269879412477,264783239475361793718302463,302264220284761710151939887,2179022326682310212490449729338,146230333760530158627960756878281979711,696981374102783342633197795423546388789094,696981373615817339214514435456319727089512,3477198975971047289,93912587254667840238883131431422196581430104078274,305893063652830077324277699,757354542783273553619716310063814089636452024930154451,85080409377229439161536486642496976853,3837403373075576790,30923328815060476762364661419106085633385287775873845729242161756411967452,3763492480381300689674971232221,297423793991231607647451102,114095994847,85080409585204574687299987454724552672,213516071977888199477065188209469172222848786192959150532952413795631373662207]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 15878429218140727320119328996286158486162567361065545663128210555199143847215851325105707344468863169454771125189995394486721767591191602186142156048843125896336590981064424894220140741447161770107567318900374955411952265385331879685487896479046308089859222080408425140586108278666648282373498527048093857486355153889112621986288805710056270828472553531926531570378831201202956024231750489513938906627311474363340640648796604425608648632235661579213481488851241668695769547636699143718819804562060362630057648301742241366696052943888011873259609479696377110597885247651689838219851722252754674701769291019347451734499354647652941462783429827351505493611965988647852462995375126982748676601208278717718803182938631253809687071885332005310251951678182103878440622991971610378614940465993313446713131352362164197283704270941522552807384427698936839255962106716053989784424448593890514775019834169873127269877405381064858759652206968470111656779935470680872036073451067901082364774753081818781500621917690885175529715696046485068450240548024047140466721170622715688862944920088783546373968433930883789372889333052188858187286717636422177734591989720106038106353913887085432952728250031764441634420370400657746585113491584361711371189994827536650138175823006481571479721077700776066387693621062597659110848497081847765523239920111996202063383022808475860957134085499650024097015862243797503151641938414947854675115619635084229878543147288065196165585072069930408101918339765831872563068065311434147982201813620726505392721054805788996387281732556042536110035974062138806309147345023595638251571041116621205259295221673834926016766036673927409483722651969914608838326667191874141204611659697662982067581934177779972553042719866224763070896108877038762414546652929432645570360762671046164963970374256497907027635700813031135462905272521026252766615320797700764997376882045521444504394881318017499272012894461663382570044731509215479707215534810137900869699597996104836897379848612903358122916017151691436015956791674679115009688076444191934829236206606500862708627661199811698379502334560753073946521931909457446572139245421666029104933467583591913594049231170463527251715535383896354087745345927779227525256469057057567630716938718587035397670759996297532903316129935431922840536488684308410985919896509311593437342760532698665638934785861690665876792612923451474234074317365571895205960367137601841421078453384980758624205792849901024674049008890877462245327026604928222563344060098984537098640307966441220872404307921115625800917743338309639328406121150211938044197289620699148582539794304791519838113926228343280312669432305470383815773443599712593036409344302895054336396788135467577164935050923454995231493815239288177101838890348277947715388306291352297804392415606757345515410218993089414203102323942353241218670830484563181739940003102681036892261814370021382318142864077476886945772082780)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3765460127175424006,11463955215390611946575209965689235706370373648,85080734083956028188793187924586412051,2535602259293131164398385936466,3050464403865887000379123710037,2535602251470360480673655306335,2535602251470702804852938913888,115168032865,22717170371062191611217722778859633,490423798216857,170159033892521122454639489427764033698,2783029452564056233216267925709,15659832762563514721950639510665422,696981374021673505213704561492348910581969,156866267028072741228235013875355007246,459410703171527897864091920,1109322436390870646735111731474,92082583827,4017692511425804564,3333066190876326165,33208012773636941134108,3405119383649794333,3693299182267185438,3050424501787640197535750568224,27586246187015568027596031718471972,297424236767143568129866023,30506011840789485118556269551827241,696975387951878086046353748768245974448427,4558058480440293679,4558194842168146225,2535573241235979182022773946680,112484989241,4209136384905228830898983680315,2476177510334664025955381098812,3060294170850303987673142147389,4110086666977708560419213556031,114094815553,499231972636996,3278961418137483590,3723878398533872686328894503239,3525799527848742839138548595018,302259497341747723753044299,3837530919917467980,2416724952245224838518154737997,116242299214,20852793184773992594556024572426577,4120019211105230444883934460242,297428516934245611226216787,20609364694138969386035817801267542,305893063652706895509993823,14020660530683201468771,4630261235785152868,93158357350,2466271563903627561578576099687,112485382504,3333035376366008682,3333035373681588588,3486193907448854429448966289773,4630261235784366447,302264220284761723036842352,6302382014662566931666794547769098085898051282936789547387,124972663165695978151328805160670423974511626729855,57997752392816078764416,3723869935315049428411557362049,20609364655448620215342686585698690,424454709590403,3621331758381480324,138858357155005623038059256952427912194374889093515,27585869787966501295511519565199759,1238013792173046924775879653823,18466302072176937791655988344489656506857699787,3050464405194052578085063244237,3367337155829698741366789126606,27585225980556892089276745263135183,680623226770473387791364998711780580309461,27747505070471805856702433655044566,3387121226720118195213126384087,3441161375343196632,295012731402361804008798683,3405066582124804573,3405066580513929695,309521760131525981647944161,411053227160635622212385250,22717170371064847978428319687916005,111411968486,4233834503991015911,22717170371062191395060335170435561,302263924956589384564292074,91546696171,4486062474621893100,2466271564641623431916010224109,1238070616704713794514612795891,3050424501049698376993330575860,24989077542822864908524257444411893,4485992093530995190,6106016010937927450537403102628453000975575080024826067455]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 4022189720532089197580655338709156681966651816421680384814266503080642994252684726797273070941519019488387189330219851433588748819805567543688671553540325130779934625707244778418718773787720311592967134978000488961279412173710223121239609390938422257397510283546430710326740834486323431920807805200657412904124888665086185537464734977410341958974465630026192711031496273828191015285723310372657735884256063148908067167813209814534744612603206841568664534331359513094361042596091505317296123821812956067244112943619365217942836083800664394043186917735900559868192735005254849138828014484787183763147798708827400640894638918130057070657630111423988088638347723359402559034311611719251917671317850426733345193157430424548796568814497990152861918388307759618410139081821603182215515594356639313882049641512609303389071192841485243220465703366006558908648653273310887624355030569280187108107665614712941694046042322064679621090432897504051221972743234206921023464643467636445665150504376550117410560002498172242267893405798421771957895802581689435067392826785684040108391001806566694180707871052511079892057549766758532293660347502600190953462057277545445589205802530402125736748910977516446475481794089341888684761782499708703400934066667783817892480984471401901785441656496227664816674461965067723793371252219157693705151910693193419946664161852870769715502828735250413895470031688307267590974389899907923422134124925217882443487720412146801529866434222548794443052718938397062065005493483187891170409912431208941463427166741387464911528626755124011623149166396798149135759785695583572835154029091079871853686725481255449113914083571353322801919681086804470344117724834836326526194246273191351834492622114897857768651653500539087028556480777256466460151397135734988524390623871701405334048309420128193585119032778365666708661496214300181830679711396068160250315830328710372799066441157309045196061304730113869255001170676712920584253716353506886270211661185907359230799335516782592971119511276671697167000238868126790977517188491077221950004293636628808969497669768407443803919617401272791604301948189549425746679809700320955678959100110651047577212842352547679010054566824810506890962755503913634162818419305706854088829358185950811718331596888432395442663731821365508446863705749396329405254270471658612832220600791351016301064220184840746341953705617246791227655650804430052135303605943309582753195469246787976381355342926488186539470454994228718690012410659948534887294672113301706832729580541970749103977775953913543966156677535858643717507661787383723236212896951326053336662071349049327517926125271308921678241638362952805412958504182167239247928208531420566486406461656852712676916602985538862050183832759246076413973223449945485488015252927337562321398303428015041994671410668531893886300579338090298290878230034942541058129708455566101636296365732174710944350278817961988480850084146320554140199413930873087630541901241064759810505056737297988198618843335872439697692510934305670042981802690299836225892596726081809830894776022239372150548185252847029898344567334289731298961271813459618131169667166491201891208051233210769016255480491413604)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [90986728831200710692068980673379477735669957802497,3981632896135674372,297423793991231611942418949,111410461190,29517817271176411789831,3405128177592973832,3773381488715303467134850054665,4594091650541500939,3109970156611273917578578934286,459410259945216385786690066,4594091650541369876,424454707362325,3495204576242579991,3981663711718685208,20852654575389310344099973590596124,170159439827960024008608363600770087455,4522141853205543457,2337513716020654704630604282404,3477198968454855205,19960307793080851865634168985762342,26611551483382469358255067009432104,3426735308124878348801060878891,771865216301612,205373595795310695959771766013528160829,2535607094701117584955470166591,2436561008569309299498160831041,696981374102783342633197795423551758416450,10385831787686507598857894107953734,277818063068333778743005314008912378442,253228318989209750445144801313756428882,20852654536698961173417839106636381,301056916859651531376605815,4630261200081402503,2545513033604531327951301163666,1140486101596698804474010824101396247931244434577570611,81756933690058687489693772617561553719,2069001871613439331491209910277582359247674,3733767407458171298338078079803,85080571874225819489404729243267119934,2254107502552182861080056156261457379081028,769334107042422681138889551621014384382071225457458093,2337456889717757894931403652028,28383337879739500765348107487593494759377320989650331243904942058467113946,2545469504010379382784339000288,3477194577924209633,343795313780239975837236632301916922334490624378664408219652002623008241499125,343792001049925450687633263355865231059986982261454998673174341828291239427069,2297850062753503484168377875455]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 18826472268776792674206001631688562475202342684696168724957448476966413075271566675543071985021339608756667880887112815029297188871444869180399269000311931342362264554933864090604284761353169002464043969028238497468291737168550341362401640559516434016152137762283120524196724335097754855652667715205455934238705503239238214558652084201871531512954049985776836377448696218395027397808568976109213905384931392430599823092763679116012112578003444580503771773451376603761079807463962772900461637689592818930430259951087178216676278145035848442019973813886529090530108662423641833215510746498395054122551919119090479943319067017570136416018250332063598827347174899507512827216624904121899468587675095993465540618486164194154116927807045800974816969985800799712298514198314045748813239935795553014803998983073150135842068234004916999340164841055428444872019078838647877888373976327020082516139473923234525511750939612825800755249550864272813647630858416329983676351309686664181154663242775527153515900318387479295904701458728972057227709177742526445108405729944420292622430144676443988991319935757371737271629103574722572746505828972906684255004512173120201802227693772081139923207401636500365240513890300669248036224516597754933879018583391221386338140727822901740385878723847397266195998009676702179485121403184919695231493581691888581153971264662334170150576481282600487370975347008867078311201501654365080976281499789127479839494410900843351363556644466562073979625673897418324052839389857371215096950246865360055106154505724656530307234157340766151372247622380231319933411559288058200464084174411979748426628891882634780943535225847677582168804540667496750687539817160806952168023848168025684104386708258838221978071853020490852540668188994083258017518517386947304829229651419471964317040233173886470285356524483264504369424108436612118626809344516079318596900031840186846219001413278123477310211816977461633081832284755395395007829358838566101820057845468237102205808943256757834902756165668307358525267083603444295245104186116281594752746095292355088919721623169070282251414133467293173676627851824233594005285577576759886255839799616067389449924519109891191307803759781296630911004674077425480121460817038117429603687019714040750735870236422098886461457301421343012801922385875447237155010945106908865852412815368549189006727194604387064780035163009640480091132243556529957594850073940644156070805461022106957347624584899853710548542709955101079901460896145507842196606487743989850114226414573676096580350425381703707500566814639074877266221867844670931480380135206755412831116776664889825096238662686708400110769361311041598268898108612005544622308845884754919235185567541281179689610607231720662654482289075072574900627815354866826497515687512044924193135574139121188264970475276534605304338676604393279897779754414538257616565489282132849466137959546234838716229841067279854633950847749496827968279972083689067424)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2436492093598800619552056556590,459410703171492704633404529,2069001871613152124565949701737520034364531,2337464144453429568333857471642,93912007043228234693993350873203089956142483914002,85080734133473633892297092431633595671,3441161349841501464,769327162902703541315192223069134201548386888856517924,127827129190346338531996587734898208608541580532646630645401118229248767775211684014734847]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1685852083370264652190082872797855556423745949932893503138264402190344735681539892301345133364042389652837519242686490925652663615537694966811871648465681455468358709119180249738456623183147418527963764294750470637815285609786510250508982392002079216062783475409955789556729365667256752205998034499446591994683996628875720083287054670697519171828092249435559712960068266533283322190563555408586524778161388735677594303675168929949294537085557253921101074181560556186216934232637109372173986676526825966979998765392110640360719726688596359495170744208850699637892087407867043175203925636979131678958565702021665784609909738929364205264726661239971532909225189239715546003019586364509001831387141277935470748548186517824650680417897610020358423068774714607700551403463823326123989505199482968030144064173714632708536310480907936429801829032675864202236753405049506031515715421264242423560054128188712301158567567152479832350746907040512074902580978074580666857669957939709767620221149771635585166771524653954656784071100464378835105468891322197979151029347931403392623425519984325594212209669394573217450387082502657761089057583989068733636704806894299133569970952394793259858202502999410831962917872327644976768427153600222543657721681563632135055060741479972646797472879760617586138929205523688213079456093062646373363426286783443875124378460281378643089515706877402405781300619455895459680346279640943261053425149350379659665755873825982099168355512907957382580056221676471350416570688869525193427159969324561185816021950676056164884977656184129121594131765687840782342466288145645995426347888163816644039887294328996796465762910010826647439993538344124901450984328586739047301146211947536635209559945041633026855404110613013444912364203400333433725285182520053409084860441650822986328485573288147406228005811570682830759424655013085000829365078350303395471070310233231125619156065536418675280093652715056255425483413871117983060846041974611527720305026569158792494896182679975184002590709913612306714906394133106310673937507238157704078460342634276870507637753503444814209852377794015475611989807569953472129676247201167518930980844496141204281573326179160178741192871040661116304023668785979717750341589060754754384482976439692249980410342985575929923911495283087409631976819675651283131093261185470163881423661552108531357028814379177903673717724804862290430203790949622631120259551799794001151965208834832964354836466739625027225887647702941841806174477340580741715165711418173447019311908898279400275823543244169181201355077776875565337834873021375695163669492410506632790830373004960629270048717081000449173182882155275689865989539238956897255015204041703637778741159869073985286657584695977647304249123142061596768649447354572920220855350495981687429142013)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [37931045989392084647453,769331549414557368011465845050017140640866565528108594,85080734143412217483144067690113285683,265994379336696616186166836,3367319021352090692770685664822,37487801590909165714999,5709649634588562466685457512686467351556275768,170161468098633368117965378314683989562,2535573241531235173581372374588,2169118801792369731151609609797,106577575495,68501521330633694358312865631516664492057261637083696691101287,127892812598385640477007882960238261437565106077296,3451261557669963940385962949840426031814673861443481745172058061094637,40861371668159668497623019035863388936560641603804909534795283340718128902,150545954107209222125317013961057562309071540469514,92450505738014917355301182520586195224621939834635,5575845156087679466052130011874439086314503952,33913100087572523981766689873870609,673538884848700390495872496288537375836680875103895324,30911422324189375053318440138456862,2060125676083438259979530026784,31731876996959236308770,551988125056803,552017921392420,551978998251302,560818311544615,552017923555112,551988126105386,4522104467393167147,560818310430508,552017922441005,1285015226278662283550323153147001085640498,38655737651,2720490848776896310,3441066791841644344,265984932693971523392585533,2792548443888697152,2792548452478631747,297422908439403290253016900,229723062540984056469471045,297423793991205219368386374,261155133526670053709987655,538793985326921,538792911585099,393639659978573,3332782485469413200,393668919443281,393664624475986,3332927621004803925,3404994011135885144,3404994011135360858,3404835679313477469,3404862071351426910,3404994014357372769,3404862069740552036,3332782485469937509,2684259734639099752,3404848875600494442,309521907705524752689807211,309521907705524744099872620,309521907705489559727783789,309521907561374371651927918,309521022117658833593450351,223660869926533203548225396,3332804476238839671,3332927624226029433,3332927624226488188,3332782482248187774,3332804476239363967,3332927621541674882,3332927621541150596,3332927617783054215,3332927621542068106,3332995816763441035,3332804475701968782,4630177654647832463,3332804476239757202,3332927624225505173,3332927621004279704,3332927624226422683,3332991415495704476,154207973137318566599942631497210281889,309521317409705596817260450,37783111678449780801443,297431763849446150641565604,309521317409705588227325861,297429992097112816213442472,280502669691635288582143913,280502669871779273676963754,310731423748648021931376557,310731423748639225838354352,35421513844136748564403,37487801487529836527542,310731423748648028373827513,4215815705018679226,3909388385118863293,3909388382434508735,3909388385120436162,3909388381899210693,3909388385120829384,3909335605878341579,3909335602118279118,3909335605877948369,3909313611885723604,3909313615108521943,3909388382436081626,3909388378676412381,3909313615106949088,3909335605876375523,4630177661089497060,3909388385120894951,32025277278949947916265,3909388382436474860,2436560992923785840925771284462,2468130936211652593,4341929662417747955,4197792511221317620,4197862859295965174,3909335605341077495,3909309213839212538,2416724952242900697401803423741,2535567196016621228330978656255]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 37947804993919629446036967529238874191573211472140048563211561942189234535549563078190851464085953828984954448311848894951710404672542854438833887549946996877094760658182098023285974879069162979898602083716827014148174740121600377507411789783667570358797763036044834365763745417868117161475045401612770638955828881894152500990518229790442225732437700826126695334423883356871723164198639074988518510182859329596096241374726999744100180906472071101802071340867232244217149993949922722887178114840848472467770165399060338256436771102922291427960015367742319868163449724708029703515308348903528584042897838481202211854988014509114288873909144462069556586382907082734074016712990540302360097954497794160971162555773948398672332932394082300902741853985509506692896095094235571343721214420058629067185732918957165525919627825003626969103677339817768221372017997241331221277403450691408286084310106475537307596553933722943690125567887591084534489472070816781998968431515370401276339493721239628129130405787030115439007009208982931689577296407642298180487395710527805249700166857197197919625204646827538125320327994287698617687062751482631925465041654376233650906876074119640043745424436879442733306196058138080646368005747932920282388759863666224469436696933312266098352993529845351483477999337954417694139938246189685865303222236933868539860555903615051490738330654831376929337560675718505897936285993952418905647200539806086661209782175947871712993259868847337908955589488135295347302468210121358617297594655320621658451450657898006172501001919969430493651714542727410603097816148042597991960814487203002339179027164719607533716870674486955848049361977328130737905896154229827171769641936240332966972711453118537464320019704473235201437337706056604293348444406938560194355631523773749791298908797067029580968283753179157889339943993730604978828750392989631840944308426337141169538527449198151384037268760939776789760927646870387622322979642696079119025210124956978326725334643318400270358968944916947830266353803704957434459043803238984972791697900989528366304219816375760239566262732936885996493788294483983211607620268950199057848456278408253785058164905553718702176682282016010130171298996648023087709774140735369017396373403659557723745138681628815762894455330795949261315415361776941348312524656910858091880072082091529156466223407584912982694588930872238020597231383555810451804304765529537929876948015575662189164501696812568855228586354522835179867270657104197463242130426283076342946782732464158911794622273360381862487671467467671538482893487006730066492987210241894344035939767864454555168254003943677173978284275394969629198993748614750314878846796014287129053894050313133598083069952239250047706763159645506997602703594406635614562068530520609711131558830918727414070178256110584847435581665210225403726264322753126660633649837811198494852971365816118165131542066526077082768944995904788668564371805771960860131927176011261376901118059709701102220103303604488188423438974219588524896497951848643820977033387487101601531773898558147576155178113874036989969838547483775391993655811633376575021682504970183373987147442799332320903957311018170390406111750774627560602116618949774848772521203560)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2535567196015630295672784437248,3549021244724887555,4341982445418332165,3765220415117737992,3549265336306253834,3765328172625969164,3765328167257260046,3585294136009572367,4161763713665482768,302263924560206653369106451,302267467199971058545213460,2535528502123531807892299989016,309517775202445088764477465,2535528505667036074292213596187,295005647204097173703245852,285334240503047360043434013,285334240394947768404557854,35421513947496210284576,4017696907860131873,4630190855229030434,20852456486847069137667561306669094,3765455728054517799,3765328172626100264,297427631382417280946880553,280502669871783687829602346,297428514592096689406623790,297428516934219210062250031,297428516934245598341316656,268413411711666180753932337,268409573888082166671753266,302259497161586142177214515,28042438072833595490356,309513052259431098070614069,309513052187373504032686134,229723652944902799149252663,262354761052221473750302780,22286297262096659562559,22286297134553310740546,223669134067878225427349575,37487801487528225914954,22286297262105249497165,295010370147111172987043918,285338963446048150155313231,285338963337961759098421328,261158675986180504375541841,2684330103383277651,2060125674902756356162264514644,285334240503047353600983125,285338963446061344294846550,285332469507516692287602775,227304030166014491901706328,285334240503034159461449817,265991427100947726281359450,35420937486735315877980,280497946928765282983100509,280496766157000580476977246,280497946928769681029611615,222468326815498380091080800,238187018189007072061079651,238187018189007069913596006,238187018189007072061210729,4143749314888056938,302263924956694953518252139,4215745327683977324,4143678937552437357,21253117435791278915695,22876593072465030004850,268414002007485336626479219,302264220284744117965897844,302264220104600132871078005,37487801487529836658808,37487225026768942121083,37487225026767331508350,37487225026768942252161,2337443589319790573790262345860,543190959210630,543181831356552,543220756660361,543190958162059,4630243625345499276,538792912633998,538793986375824,4630239228372861073,538793987555475,2720363305428074646,2720490857367814297,2720490857366831260,490422724477085,354083282632862,37928757881468377677986,393668919640227,393640733786277,393668919509158,4629973128035975335,4629964325499453610,4630261200082452652,4630261201156980909,4630230413756874927,4630230414831403185,4629973121592475828,4629973128034926775,4630230414830616761,4630261201156194490,37930739474106956169405,4630190858450256062,4630120477893869759,37928739796697901482176,4630230413755826370,309521317409670403855237315,290176585581998174660509894,4197618754828648649,4197862859294916811,4197814501453873356,4197814485347745997,4630230414829568207,4341982445417283793,4594091648930758867,4594162027876532437,4594162026265919703,4594162040761762009,4594091672016535771,4233830075610841308,4233759726461403357,4197722126369964254,4197744124655583455,3008763006370988257,3188915809838973154,3981454775251976421,3981454775249944808,3981597725988634857,3981393200988176620,3981454775251779823,3981454773641167090,3981393200990011637,3981454772030292216,3981366808951013627,3981393199379136766,3981380005239603457,3981646106112901378,3981393200989749507,3981454773640904966,4017696893364420871,3981393199377563914,3981454772028719373,3981454769881235728,3981393197230080275,3981454773639332118,3981380003090546968,309502720425236019299500317,175308412312760893750133026,3549265338453868836,2540197327416475942,261142145667614917404672297,309517775202462693835424042,309517479982482315373723947,309517775130387494726549804,280502669871783671723475245,268414002115584923433713966,2436527147429352313869361103154,17850659863081540034744737921220918,2179035627817300534069326528825,4143749314887598394,3404994008987877693,3404994012746498368,3404862071351165251,3404994014357111110,3404848875601019209,3404994012746760523,3405049010607505740,3404994014356586831,3404862071350640978,3404862067592544597,3404862069740028246,3404994012745974105,3404848873453011290,354068514881884,354068514750814,354068516061535,354050261139809,354059924816227,490425408831844,354059924947301,3188867411731562855,2612389060799119721,2612389069389054315,2612389069389578605,2612397866556473711,2612397866555949425,3188867406362853747,3188867411731693941,2179035627817282466891573248377,4197792495115190650,3585298547746292091,4017421998009041278,4017527552736051585,4017527551125307779,4017657310945821060,4017527552735920519,4017648513778925960,490433461895561,2436561007091750048834761015693,3440890868370456974,3441066791841513872,2684330109825859987,146294192876287137892549014,2535528502124990996161800454553,3332804475702493596,3188689285479154078,3332804472480743841,464018068881827,464018068947365,3981380005238030760,464046254801321,2792429696632897963,2792548452479615406,464033369899439,3657351731121373617,464016995140019,2720497454437581237,3549128999012024759,3549128999011893689,464033369702842,464046254670267,464033369768380,3981522959197946301,2684468648290959807,2684468656880894401,2684468641848377795,2684437870555316677,2684437855522800071,2684437861965382089,2792559461285118410,4341859285082718668,3188924607005868493,4233759698275680719,3080820601482789329,4233759726461862354,3441126189897171411,61872901898065359248613148922386983386056200045349605875532244,2684330103383278039,2684259734639100378,2684330103383278045,309517478973429688373101024,10527149636646801024841762723943671102467621349,11196259142108252553504158327108240131165667817,2535528505667036074292213465580,149920969902723888268984815,20284588632009403533236806792135156,297427630913880183925654007,122301957790520168120546486126290289145,143571552982982603536125794335291359741,37929946913125273682431]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 12147186009057294209796282290712890333746031844592250194497367988878922789282472589625977203095698396892708647293932647162149157800789694288031415405918491562483072215532147571655592233853454762655971673567733347493484144171960300666331081109922098684629268962317234958009194407950468569553787679815709279031373387407593725696119066972967809875365859845474954921031313083676682566660218931881192252054945744622921809861817497948975507543060613237619608724935807173273271637387929016017659819859626177448870558759322423377033503615166527466266809397327503029138282623722816597395636288467299238643690924549042449596190105519788508487377789848564035541345876388681143919205114733585877443839854530888316101142707876741736575226624410723113450168887077342796260760350480714862553991024458269194997132218776682823498689727539681514657548139980328753837258052596720362041442879212632231026280078794405544806214290608091163852579689350682328385524920101333493349646447753702778919240318191710790630014636650535390326089504969263664612662211647831186595141988007609681491779308309283728442958895235200152451982292333414907059112374771588536475777353795400882571142782278139302597356941022562965469144421964469237239436066027576991184588456396720988465479428491675855597391031658905700130610955669465402688499123955649503480520631896792689214206222405504369247229552893617903647726644867029168460721509707283175652855358648867272492949130499493249498468872652179205437644415791528936933011862185711697955983318766238789016106986284692606009094962091961102035858711958318117370061934341705859653054436919864659383202434972273285079314600926233779680708017119253451032715834795752347422035820817280378793011740338424494132705106248334380911573561330052040764623576692858033116458811133270891536500516336930525291823619769296966974336617492913346393859328864526929270008875869670998819048468566983536388139321849594149935834138717452118962643568876070256308368955522599737875794046059453604534657027677149018840828024494971177645369923803984602428522201065772675948779536279416192893532808041222164971408474340621494938387343632630023236157047679624681836340618303514933318702659772272946149302948536005126454938237928731788434263629836065181169772017648364653805991960043287063309584926259329636832497168239846195340838615463556639633347594920020695712271539026957011062972249919742689997660908693442844338804173657899937498795107247322646969670260398956476727635808305709676301966795279412635582748628527421335040129690683906863937839130821180433725141804795072414338805987142992915265557364499995582988685176796513499398714573582959628344902892135712698090738499711826961546583288073695211464114631115952122117931810031486436076103073086068281279811347944677964347060758279615990387103526821882934455879519954643881800245106584924468015451829856024352769045968356645513950186313228253413625080723747374745108986118399290747310111842081450841711104233306284165011244078202988371709050889278888854772489980068738121760154652804740064186930689057107830004699181120843735836127145241204308193571405613387019818585210421419514068117008985637004153683546590870856252854971462444262532857618367722030862292095656531382250182316943705263256252151169904297995467618945538763133853185477956595449759443664503632492589567978552435553344976847000946949404307601670144544720363200339335417859229687157504000758338963214819856762931541875604145951939992126383388042378334551808967476655494424589920675715804351995439106136711850587578241047936730560955396239220247103278114376493667056311649492997902645156280068548229444987889038872126943622429520344928761031198535214544568112867333259454169917239584481259016612746068333720318564731504530095777335904492856498000183958525)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [37929946884537971360256,2139353836087882364922662502916,2535523666420253364766616338950,2337513715282604654742896787976,15253956771385234015140285533536778,25152079655010832290711485105259020,198282134559812185060819473,27586265879205292035013291006378515,2476175091301586310099578536470,2139353836087882386913431929370,15416453739950231814379272806875675,2476107382895605861988705387039,302259202013661168930734625,4017527549783032354,383169562540061654951866799976847617461420325283185187,2254187256799669032443614272255614113169956,297429992673582371052732967,2684330109825860138,2684330109825860141,2535603467921640862318437745201,20284826347926065706763212777472563,17526081853240902867149067954831926,3495186971437515319,156862210239066709674290442923715772985,2684330109825860156,2535598623363853195227310604864,297429992097121618748260931,15255103658602459515700996044234771974249464389,24989760928045218410403830220603975,204721881687186038936824308938033480264,222460061232799144765309517,1584714380181513557326854111824,2684330103383278162,309508623383326412218057303,2179028366293011051304884847195,1393942805403856879120844205304995382182493,20609414231083943021740793234997856,18012958763662678334740471512711780,2535523661107591056144028549737,2684330109825860204,2684330109825860207,149920970281085635697590901,295010370147078157573046903,309521021757150925104628346,2535523666420253364769300824700,10141838700878394271466484942127743,222460061196770348283216516,309521021757150927789965959,170159033218937864742479990513139073674,215202078700186126426981005,2535528502124540636199600407185,20771604091377540020564399857353381,2684330109825860264,2684330103383278251,2535598632218290346207700861615,3981366808951014065,2535494646297624510079366873780,285324794112550221240484537,2545513027847435536416636584635,2436561002369383513182115218111,2416686261010268033102642430658,295005647204097173703246531,21990987068997288903366,67599803537030455019801623706543505134179259663047,27586166844002296904693072131670728,2416686261010268033105864049355,20852793179936813270069518511358670,2535596213186131536233792160466,18448960055855536816853,6302382014662566931640207066522772163902247858790628344539,302264220284638547669566173,2792563836246082271,295005647204097173703246560,2060145019929569753386556736226,20609364645776032742297244255601380,2535567185389152761320512439017,2337513704212540490127936209645,2436561008569309264307074974446,19960307793080851865634154219389679,3495186971437646576,3109892780635281023997754360562,20609364684466381912979377129997045,281697426664160543833866999,285328484181958493836559097,27585552825742073468294968369890043,499231700075260,309521021180690181393105663,18466302039609634781960465039515648906675241729,3801394362704347906,20852654572968357435842393868747526,2436488465935195234675234456329,229723652836627264710787851,2337429079404590932757045986063,18466302039609634781960465039515648906675241745,37930739474106957218580,769327161698256382995180008410495449052192037113840405,114736398373485869620496186653435669978919117669152,2535569604864105482259440485156,1238048853825864983209378202407,170161468068920387845521461627902116651,47408694019963808454525788704964874314926229697091270511215560,19147822824481824389340678448890828,2535567187750768374711600235474,4017630898506548181,2535567187751218787452505572314,646597561524917072112302978412649396959350997580923868,78930366266410857151555290707096860477438258988015,12692512971774623499252,2047263015195912298374586365444844231083007]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1187817080813442392202142352721249394903179184869104539316619088470585301991672102819237468190006536740804170656314584726927814720584812314534294543168522556831593621896541910363264923429580219577435989925683403847442976720593984994271662245708830479598066005934984572533643708643513150612278393137608075426613552170218439291712763380660896779773714862110888524123483347761692228261223547711641336469252710597778328381625855436246726772184128769662596575532060866457117710283864733774158906505310727163316501625769817530039804487282303863945911985538645408755180862607697512249108379909208370799887105733909723751488196618321335032068995455608632105258860844266978514291904470276700400047585689699951103295996863386068404718037181820858769915385607194153706617647926162716530466201428142159684277970337716943635120538316796848281761296173453622761757491484463602798767577812775921950653987620283131760244102432550353944207782385202958590765789310159053402528913008326230804610422279177157460890745960847922190882598309958227311215407001031331323623654965069181278465677708652278997526209682205126456470785030387984244830322924203662587553069880675184511418696653377015863511859125269044513965633004083156268203847473915540780307798104357949526340115615021909577589666881467646900509579991501055601898297706713662408610396151715550786457745223280771844840913962635209323512201107818211266642785491883156870450655237298517770758700252373462516251452987498898663032387842722693304775888605900791914071133971235749730783095332029891237964644529065688464044969271146273531729590336220870865664034072128831626504226223246048917409069448941764363735781082442980168920853423220506890832424696035125733110802364727776396395495783383174442566322789948869633220640332116165938840620452742055352924201421758843380522409106452793714341416505921179199683145386471633331745952738710618428725510242295250344914982411638669873550327761721660477518437836744776548596010892422692735018549771438368664783348083635511730149000885004971295274974838147732922721122986275587219818651154282249499540022619402662411503719925005479574371687760751595172910521887522265016510501317221895952774746418503879376807513153096565796105581709043044084885389896529497139495875212776719296635018583054168122783599675840866809530180619382473811795110002745772567070073980271607501871360288015956646851098821029240440433089647882822014542351269090461046017850282508821134215996376673797558364502499352500455297316632563111795465832259859493203022665731159976446629485213178864875634027443027867126900099402306367558689373046307529722413498544892612030059315048655991342132203426025604638320192544387634291034401507097293743978799967830758607001009588539075915775423879484861158914462656187648893668697661511019623608345694105115172189978597159572519652521159782741651808067489783749147408503721231095269480226006177074217013757976075762772395862879270371186146108491831169761511465415098027637328785102712935296464056666336505178724193013041411872091448468273840344708785032346986902372511963042069669030950034443436559773872687616905906686826791071348108976411481334307629056068)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [22717160450616915853605900854641666,280494994891047207565018117,1524528813889644065767298147459088068658185,3773381483992360453135567307786,1238013791730325067010071741451,10142403271655038960188458810622988,2337482279668384869937622959118,17858051731749663425551,128627399646056407964234810126235696050975338185749,1743213024845627018571385029654,2476146073244380346104312316951,309512756606876441392727064,2436488465935303510184976663577,2535567187750786389109841249308,28042366006442390668318,32765381086824289354784,28189219284110676771874,2476148492572767907574344205347,2476146073245118958431822562340,30911303466232076759022496683541541,3733767407458171298338079654950,5296789533019686029756667299489560062729874928614943376440,85080409288095339662013562504493024314,3495186971437450300,180147804741904359278658621,101210375230,2337429079404482815578589774911,1862011735332622067076780934215,3723878398533872666537954624584,2535603467923658562909209248841,411052636774753270960899148,48110946202018612757581,9817646992406624807371227928347728,226643190928295174331940802088114209883,21252883145267837027425,227305210865712783876408418,3496082919915378285557447804003,4215815705823986788,642515589602803595958676154051202298627174,3733767402735228284338795332712,4100204916478988746560422626411,18300899646328599659628,206039913505679740117301949739347788910,26063205166312362086249843265644652109409938460932469823306169227234034800,37783183744840985625714,30831451430300949071137459317654644,2792506679895147638,285332469399377498902742135,3733767402735228284338795857016,1065649544302071881089980093445172884112340103082165378,2535528502124558650598915490949,13282808782133329282182,1197918891975525119661934657561216760562824,1197900281891118428904572917376958551966858,2179001770810963632963569206411,27747534806420633621568619306337420,27747534806420633693637208460543117,68300335483667080388884253829968000705657047905480657463035026,18824284858377510411205288843822227,37487225101557207549077,2337458098200855845303179166870,2535530924108971113908731659415,20284737160647703765692277339341977,229723062540948864044319898,1399324179427639968272745837842076774581406,706427051554365625834143492127163578787148578003633311,1399324177723630321994877595137250693891240,667526628785765640497027632881392705250127360373343434,309521021757150925105153228,4143749315692905677,28883389355890008650011869976872142,2297894797731898208273553442001,4278468282136083506145896514770,2179001770810963784696173839571,15433313609565823836694997564645464790700049624,664309612308520435584188337802003962610906,19960307793079966421883437695452381,28040672415461680235743,2436495720374529804071376504033,1881896164924355467269044061410,2476107382895786019169014334691,25962752021863400147132927416747236,27585225991437814779633170419172581,2337458096429626129665635009766,4017630907097400552,163514841322064001615516551476487963886,27585225980556892053241357618431215,37782823236932497720562,3763488852275514107713965409524,81485362583911495207661787848732573756943439381803,81485362583898867541701831147939987589870776108349,215213000181497272615191882,811316249306900857429240871148999794279772,85080734143388035129756943588486956385,1214274378174179146494234483844217586992540,93547077436444672696062586681227614624559861122477,5575845163398433532006895213428868005216699828,33913664632962464904868927460132280,25962752021863400147130722219247033,4659232477364947018602314060890251191738591032518390891979,418008379793002293073457774872403118406535586605207501022614570491,18337487205128778322830769409115645,3367377053923592946074851100158,2297839181240445217997224953343]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 16299583446982522735949371388140215520422589257789609761602547182984772187293193114840771971806803038446505675346930158183744363188143253046524753532852304606430353863500247955845004268894032053579377970528383372940696791045787070559331256217681795972055603047541596118372618657176705147311080328494722867101908411513810453750841411561572516949997166808867160197460415748813402261800555472471932520300640789669261645302139500600891501211279148662487009759132591204979299559650779276730524101144982768765549500671578509022045618836834132194607747831225269254918237856439891445631351043222708614188205036867324631232628378223559394357736603597705972539366173523378636033548293947203014008104335421031936363733935002860869084692359703289641376372014733014375219003566703822652918101815583504476467659525195556593987008707770711193769952264567030673843064114968132566240320129423901284994460357021618131023875363379244741267652711831895417007678194115703974644253421560511597818823406098972156238820116921298939045225627260576538075519409769345588780643932588677201035999956064866941189845711294748344686165869340587185488023438828929905978656126278371642896445337662853950408030339152013116637116629200597532379474571795418273573249802141472270142973068554019449678521473071802831549296315553128873870771523131627862591403859504657365054220211066118338112020847737175256029984242793797427805007368358017101127939244107281884761782389460719944714430593699893408368151482490177409055300822762442920084326621424232120526706479781672230335674898390261743835867101756042391130349026493682118432829429637509872323408648423942872279798687729670727591508090103580408476018559077680879001638178609197674510817613344536915970084865081530706114718654337251014137327623700904028844404836966621523920500097329875687736657035322685807801981297718812189185926582408183208745482027810774532321739479999684995218197787543354535788881341049435268310705239168041782508695419177112345662626413651712839652163632863947071669822919513180561250940410407915567648282301791735339937488348010358333845419691346769299802540237421444497329363050247340124943917464503017102462195647251590084477138302313491336896731723278990640476783062619463416259916300631492126822666151507201051084381140354743928739720216527084188986170459219819070445327972718599266537921355180230060022843776544366960900124658883383181858794260314282965828074093450561287950532259310327041439726124630131203646506270602793151391649584421446827823237867775193808064500859163947823658475233728176377218969335044983041309424100104954383168002417313127960602737181464567153209630205896079762527155490512813892102484493345671352693443686380361788127404406943097463653688656141941278113713425910342283308954465005715595404956725983419712760944187724539428190175873188471318097831401360058394710120273634201492572915731875159780988832180518247286413415397203049062429269178974703907792856274105599530755427561400132212230222311996100846287440395851761139602271655257404766340083738219736327541331823605584974264808493883200069874506611153948831340346547430055366789448869933787515550679251849405118816821758472036318182114813)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [33588938105379061547684676461807191,16771521681604825775663460043199329269195785819,3723874771756071542481411688108,25962752021863400147130726514738862,6646319050536228330967472233524972126953424582,146893000270708856913884527668608517859,249905248999747462091212986559145232102,225986365603534356059242272708207724264,135411646656250855805175531,168831915772476186308621453178810943215,37487999839433660843761,119848754658780528054324821821315205604740940383986,85080733965124669472608123210735699701,2047364698541441415172483214561370580338422,22717259502745167768594296716543736,22717170371062339221214503979599609,22718745070691584386488228943382267,2476165419748140159138847409916,2476107382895605932360134903550,1361254429557324682462814971586443230332676,3801394362704545544,1344879000557802722470616845817822044636940,3367337155829680722567013484302,309521021180690184077526800,2476095288618922563323662321425,3723878398533872659940615440146,297428516934245581159384851,226643515635068917960173078364897036057,15210284363557081751433864475798587059782698784,27586166850049729907865421857048355,2254115479218380344058934179859904699451176,85080734113695608074202036423965165354,2337458096429625988928146655019,4197792511221352237,295005056547748127702665007,22717170354137377494408116400965424,14273816440632000892361347652836554350779189041,85080734143412213646149192186953713458,268413411711419864377476916,85080571874225821260364224518276400951,14274164812679692732877399520326077759037425467,12489626073905434418811986734981910620633974594,30830500685095894815816463125727043,4314108217450252798949251545774889275193896077559929369602415596881750,1238062154223976492112805775192,2535567196015630295673858180955,20771366402056803282831449729025888,642515589602803595959118929954367221745506,5787194094233863255060354343593866028352467671186836080487,37488234042038050113384,234555518669993259003955061,3723878398533872664338930386807,109798606755,12397509179584054872049,86235912058263973288708109912500485484538307168246,309519841237596600508762103,625623914940334460192638955640538552811574242418804735]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 4758998031046199065492724619552803981122025369261498696097089097204728786702459714556403888659937061160697702220215574534376710759270440685703450612316190597704975616723564402465442611070036427891648646096255581542464245728231188907212855967102334449485278503242549577891269506603670561663354026873730812406199148859713118242036245942663870976612099173850292231558993975561042313905247087914274647593197055766110424021099185405590779550239590403236238283435977137043318075276532835302595169118380569963870639612551092232822054132597219845544897099615084248471256974953202460105021563901039435272996165631155808063594749873736041308733818369529028041569206765249668510939348222870784121467766716905823163442802656359685539489110340332606776154364851204742510376675601828142484703666867970195724929084970950120992408891708845735607945062981379455677562112791881746391187428044316180902610884884279191326266706976934198277717059149297307351293401236760189282934610094332486464918355828802547420453691888404362957589645182154389422377545511495144340505387445340512730122208339603035148295704463056195467393417876805006999120210104124647431841320384061473909437103134709045980297807894688575990168701006474428155105360281143750642369312829560000496999112386555191367562447514328576724024973817063109408534893275393471514661478774620772103195104746445856376854697725058759522387203445951085990578585475801441408386150756553179390729202363240827867718375423363628894936270012501939931689382953094879335908419706983943970149013549918578249208416032546583107011500044152338056744121517251426192885465447823946634291331451752854411295381764739769510148367163544660057669719695190778087743738603804655710308848204938048070713693300140735985525765224454567696240326312902339711058740229631981193240207698027786550102666331175841088381969637519016970865379297219230147715114690253700504297611974590878385630687418340759377014060040460314882316579150946939576402681645995848320532417423068636954464340305590259550243773338185304451420006949339554491761876660009360671176463278403075225404805206751870802922395738281259983798052880236113779423416883965021013759408930358131653623592014218993764803051766771383727837618137791759107643628578966882369414223862158540463967490256727528813474541397844232193620151338413010116207630699106037104087990856321206965755190913413673451455472154255833344268961789319750199224043803525625750272793679244219829067988741988567110148175821955786176034338226400072512939678071206504768323780839547548413003262441479639792746446146841439580544737343682621377259072703504871506177434249906714899352440738134573397165145786876909492575083889569499646508432932316784396975845754791330193797233512416129217487370763616347246126920113653997476931473041788657142941645323481565263391550880236801188498498257227759555274213164366037782857499330976538706582326865512654395194873451685112917910621179472728708251620724409087760060334914889831638899988847328731081862954111927615101702741797963212)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [105504950416,17858051731750469159067,14273266467229236316095108968782006500115368099,32765309020433084532929,295010370147080357133568206,2535528505667036265609921186001,2535567191292543236859000277290,309512757039433114537937198,279293744052100872827849008,3774780905422501054898903207891307655882146975596871101118776196352309,618771989268334847270774545426947543012049803973129291789610142015,1197918891975525119654703263668344974100886,1285015226278662283550323477439163900250551,170158709324451062379693569562927516094,658858449109192012627230972971320489036224,175304869889349600527141313,226654143617637150839737125432659167683,413466503827186209398770118,618757122246793435658722916648873471631722708436429514215707691464,4610661042741254166782012891628135324547568433510076493678295197731278,1393953437118403040863017343636885652523472,17525586564783575389440736481790421,1285031842845801787031724229792803236760022,86234306268494738473472860210321522283774455990743,2436527156284762246770531715544,2476146056419796701823042996697,261157199273657172350487003,1328619222669582855878049419009986155923935,232514868131954004931110808216971453050575172169869594855544329101388710431209,127827493514894996175118970150885213729081391455762761556692700431120232897310717930785279]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 68242001620898366876538440967484142900057784759872315277719920055355920523055155283233511212367199389365852320197093193126563018545558776062806189187809158781022414280613071197982939415749290602858211554937417322073528517260189640728692970029174220076208715606188686521891629039894472539966771715886378049412495020282741177621931146758011195059742411873897220698137877770367574023525060641531945565710913112954038624894295810003915473646136523405311276427266594487639756066489527393678876100788961343592672203666652305578408168310522046261952263596004813866018205500418130342851939917811796586003108513064034063445983878502768805727363949999980057047301142223286427767346647542874970596896117660391323035707713879365042542736630218767134458391439070185260341533885545798998993195714209374264518049334126847794387483711054848942483373174125539385441578553248314520667456445761759762914791666329574708546801032416120872032370478290354700928324587751976888792241422596697351921360094782277315073786932902692389021197961382931919212832708505721782145782617429530707116074900066503122977539224273302855228711481338499969987783576308503441434320926978260674233860477246955210046147179091332635217941529642491783489826839774011518336849122310929896909264703111748548522978278574779287560598474884906018740331790370112066072052801529733073989972568900482677464508080195368471990019076229406148221894782705332494307790973557535990110295341986817747816820641475127549591086981755482327837833920694312684520978795287545257492826545544444360947477507037834259031769134773538052418623638428624092564574480100175807789790209374302590956387922457024585602846642259296600479454681804099949418886601862471711209863512527431280436631211138800861320796483685141539980549222101127548779601249729686951720508280935636078112676032884761919066051402540790230675467136727474623114031845802144792310144868885867917747244722304550895163137853017877024305756610216818580363595622516111052776578067195123096869196950841215138197454990688528239657117862195259047456921989384219313009679582208979561547334997509457006575977309962432291247450771523693691575970373390978021159132028392437529190813206413483799106351349490457046743582546984789934554490073158949849139645098188145672208789044052323771142146839985673708084455379543444462353626793746310272829218119511705634838895607940802382419201855454145244614894051724018131158507805501131305220577963331552125623458349025248073178827946691340262188776249434393653328930420582956092582454860145269149450435698565852680449191063396995495446840833378018123341133235951905296273047650935689746313735304692577589602985452448257110758221858402011099878569647987944284275519625431861019514196766567338073410767011112700922835073264514351001116035272395090715143044854021867408667908741873572977429623644926583576464796152645638068486018380214286974696794532834171465402985895777304380589)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [26124714224518503280485824047729186,297427631166020182354905655,658858448865713960864436326133681142155833,156862210239094517034951596363058399856,309521907561163228909554289,1938474340153017067907922094401643416275571,2535562346143667053300809353848,297427631112095733008059002,1822462939316628268801447447167,3367337156567640561909209123456,231611788749521423337263323027111595533474665413319645612797701366417462020753,1938474340153017067908659910103793077471900,68697713851867103930831332138232787353626550618836,2179001770810963784704763775853,5531243660372570391954428704280759994168265600,297422907826676220648246145,86236804169756299790637516367303616686244231924633,2476175091300433283033265490842,5787194094233997162980708141287478888576262591434359196588,1361275699802376316936865365077314832845749,20283994316822040548012037682121657,166838073778777038256556068934632360898,1852886943316519867980027515280622487270759779528842883651740451651074604330011647]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1650737251655289054225155048873233395349759653829560954739106691334285571140319902358139801159299467769875173201224512292795444510630249525897915691165799070518083810905005446163353505692250513217549804025309168113338367710921800331044292172521784487284454038014466458824212486568240087539886054906184600947992591189506814031895378356289911576723966430983959150715814023268129644679084915789576212701534511863019875403163401528113411869032580519502289241745075277121418077133333717118821876226426287755903084993724975304658156631710605894606244077992377543648625461538975568350151729676295871646608810593076317569690676769131387372495968303234316071926172142503534312312875487728804342315536524634299567206446319720223493945728819787649053226899023838447492339322628894664201477668547756501087430534405984543250843395667450976989258690551880972462378179092173563519689105373372418996256007932752139290518687031047405554524141592863869850505773298642249566103590003034308009561299248302414855745855828038916630478144063299232253082738687837689911415446980771236591610306633383674179212638277070327312800582716418950441613800898203154203269962439242987206448472384309294081378835431116643238494802975832924261177925935552831922879731823321960315493237992900599138509161868833175488665970035356970334484640247796054695906674477143722567208969242556018129642443072579530334050725711990200758156461051041511808550454978304044559016233953417070128252479356337397190198555129505661108524789167189918720746533197255854963013972476933571693168295226615696527344653526096827882544161290385807421221876482585334687438342540549246512372293910255409326687127108972692015527845272500583952022081223387171047823531666956406187968255172718233960639348702623395620708480900988728809859638966158750735776871206548841929006915386031418591103234599297598428970993317751152722914510618571118213565270798529751877905805979846960943635091952110896225737326289671678402412050607712657399897984567585920738172642145571171000723543908597916210754322526434429354633123273868427724622398360846180552731621321039916852507680382274600053609353625760822061022120180359390889479524689219026577157306895816921323622098498413215762582352367740798941940616179041456067542039091352849281690053209086164997926497384895204295161088311934022575897715033541084916237607256742181829507718436273727471242520660655546487761610956474034479742394481822865953947342390664479000733333826465622675324524331741181235349452276968259261302340156098388031894615764047461943758307341579119029896494080071482646796001213002722744117545274629801489597529323117811956334435502367188303719281593195758327762357064471203658760933527305234846202733718391723202348134660948947826061050545080325226709358049325480015118224588588647000754779884829985210369153664622641029578134051696596671180161550118716984414813884429950641048377)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [309521907561303985727753229,1247978974936118802029176048663,309519839508108785113517082,3050428136091370625695795006539,226643759073511432396268382818698677330,658853796243140807549270786352065028967537,2297839179469053205634442611893,2535528505667036265609921055961,309521021252756572595965204,15165900693756800986149084902777817961585069334,80427705783405450165602641656563780901,658865096222726604226061904399096867867954,1285015226278662283548700163927687815777688,295012730825760305089760666,730416143176258074300153407820762665722816772071640487,15165835354225440182824437771475600334463323573,2416744290924628434692885630391,142174199166396578292871409155649469125500827518677870620502822790231013883204156793177186733334490265343347216138201162611029314583128231423]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 31083992807051816411497471513927774991589593415506562977973624638235424520691101914692537869454041308126630236675116143941627111651493348131278261958493054805341653122065683243212639022334560057501834586013045103068873148688786044888592562393412333888157854332986922731003445368802345708562155813709912599508126432384130374344617594296895516244997422571782313710335300548031616880860498198154184630192120573838143148604434465519110531208948790651279219327372691462960420002495948970740547462642911842795787261417742775279713568958270590933428506158634089270135532096890230153002165870946470288244652504523776542161948608884343234966591865789698058786352072287215218836339657524789803324191643801329645118556092695207172929228826717354030724408430706166536868846422534406886724676445867163668236363652555785726085862108555459852981327944233108370757539675115524491122469272036690103163475401896830285031235277083294960958273068200478162583602051620485489041162488844224080916831033413029168627832906929610962853418327795615624348423891678037105623204942169370782729090259674725894831887401502739362571146329682236042919466211824130213544173958866134553237187624267610085132035273426397568418861936642202575509345603301243559273646297887303119900840190319475634715331835574475355866831779487163233031324376943706714909157232701581977042178559259161417006474878052759548401334876858881285992260149888791258856282541279567111759509804829805121084260360635686465496285830310548131594018077783419973477576286197310731694575696594465982547077055160008220589913899408938318402096555962751218844184091350183394210012798328579551442565682394192808602591845801270194970932525132666660709825709612422187026401694838376744039749712247591373204415117450810704432442914929235402831075883603623411611073460211196249260442160095145906964551301633304571031733615118203516174852107751241211789681382382848825618802332958616203067849987401984683114927940661069516381643340278070920362798016589910687017078102924533943403114147072385732388943801791872161853871863512604277410778380252687316466531580878605153288218411299526424842499987824277810563445442102455491170683695476820225444510171138379809639259291539682322228447457651398874011433614696409401395717273724032948106358979751244289458233405041884236202733257342052575183676804698815596407194513384942191193174218021321751324718404438382817932556657195630658938495508818472669400351337884233619740979525556540779189553904806616116394506133493795851682462363954778052651166771539708502723433853564373720596616984823692624068702447210519550530686370356619394756926723807064000364213578857829588482472615805919567502783310551850423324228786213904222333400273606156436628627187436981588705549900200407267992105183366534825863810598993635526797901412856423859992989517329847666424165444913682879346471306393781206900)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [25151049593384300097446884882042402,42387651298888115201755686329662475832165038607909,1361292980740154436856518908881986309115438,6228813249965695334947230678499182414910771851860659555891,631628548027845799785976246170498867285667,1366656405560674075246186033332935849627310,766336930418576996254553654772418125700423888847654586,222460652141129844488425147,309521021829358071516581564,2535596206102581858116599205566,10385792160307066378863977521893061,3723869935315049428403235835594,28189345439883876683493,162184964259451537130030833662134472425,79098477698488855743814094301329772269,10526844733674801426830951743111826557738307362,7847215342622820054804520783701611108261399958786474135332,10884021465473444963238245604557843189440859948,26063205166313768107998712939981144931159657453355250417371542852312125279,222468621566915249094479748,10526844733674801426830951743111844150729658280,13783254491442385268529148977412530101883293618,10526980856592808239363883267149192021517684702,302259201581102276361801695,309521022045381309847850977,86235912058267298224728774548633766923949392678898,706444591581298481809168523795858271680894443157606399]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1650752543571828905827207649601201135272428139610159415024915137435733073652880268649312750724816062100557603209305451109407701719390432710557527610181541101603328600001865273891489417085318558098966705003150020369697120521344195770290006584478399721232997206055914571212192948678305473047908762276799448754635819204455122806613644784150790154268426397774260509391585711163302499010100514939336809367153032604423565484357798794017853168550067899947434923901915116482711107186111976648242773720015032548858394985190570814686723926964607934024777782965569492807284364449898765844524380425221573897509471676751899205625436450542124613837418151521561546940912007687008489366274022463062146468587543283096257205753661274320752749648407372409410627131643121983875067907029417847327677957582990389754753059538562264731154849063046087314707913684420885102125076106216578204441483807414457813775115376821228695930651516530748014886619590107101326570975621305642989647380599454212926620674475310606627326022749653318199099691435999382924707403427570737238725089998665639719785885094377384265034352341676628952217853535624612128375028731011570731736903970670337104197770803960907302121492759184677501043156446417563983384729777249663848490839197757592217848678457811105725777424708815355672012421651555444502053293659219556130932453022247821086533313308721855634805147223826953276706979774108263035371880804075287032369019824920945334055324966192613394600352611153764973249977812850155287876522723103718380057364808215814711607197891129648941385070343265404551392665420944881426901909001301961609640491430706034942033116140146717767923963809736186313102708591303687847875033070964692850337545413602370948569983639342535506554600223240204592984387825741703494075869823616480897716637770452520136378547371717072387815631852500533052821901961333251899370366265209021819409497613633800967597963993449216684911766871199513151888841174852471025607825944815385663447679320138324027284407357512238486477849054942747427824710806113185498960084601316096847006358940777494579736086862706847585558292056934999987844462257321625193572585024424870477564609941922369708838545101696443555299556812041957542253277896176108474699758764847880768062084558938536353951855255419043411027703259501924674969019260206702067865686640398776502414621586874349905940971512565548773790852134749589114780472586007486304789652608126135472378384090627209018304493089326549500637885237765597707208277769482129467618609856298588364789669133494418439698034246441950030427988514130979333489965847154342812710299497289955679151805838507530862427703807756509577059202797618878937232758447803948301566709482558515384386838359661595456357351874334603567579218510058273269965926103972525639593404748176632634201261194580598476243375403157720772435909640976745541988054725420109742988138901520235504482175562365845194675616)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [309503310144506451200987245,59179425048991498457214,166171349855642718747077261668211642498,15165900693756800986149085640647580909967134927,2337458098200855693570574536948,19148456725941313282353925924475125,156866753964348672236113670823765496055,156862210239094517034753437979454099748,19960030464284773226255316719292711,19797949462913132638095028219302186,1285015226278662283548847809999448476373294,152341183373805277363196207,297427631382190764369629488,1128509460162402029659407537989890330717951133055865144,156862210239094517034519206818365722937,297431761831516819572937018,1393940146785556508817078775978911127589184,3070273862641348312204681236804,670710146552133,2535528505667036074289529114950,10526844733672935157895755993785507415884878151,3723869935315049448202766668104,12397509197177315578188,163512569563420862270546472254109962574,1285015226278662283546781576467426006946279,6032608912439910294214697233849665048400898521042154050042,17710387678580137284091,28560178043942000792429181019378173,2476165417532693142157231280639]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1772157305434627422342036150449586491073506187473722236412178738407785868395079636200339850676373281678113154060188982606257244363953185963292952761223944171432488816891534972874309636208876023099574615924528085947170227041103150474813614581831070228260452447384260185658390535383758089897091996202468303949669099618970945680389372362179621504561727834240929331149475962529591736551434621291705518560702011959241779748800511221921751543470093321492134770319844297789917122895991982868029433015360655092449348672780648293343642879940049641992606159183243428061886063034800142324891461682385171941808225778373392721685592914474639322517235791204015042232637712138269096141520805830186748010957602618585591148564591386312709825831920884174964492583388577206705572751124032976483845217857267575889058177069262044407330327538885689396186118911424785587026489124301435499104110739501756071108498627944633632934439187187256108503325532237431285708262992370373262751241405154869603065251863567365335751793976979817467245282820690618530827033745165491365066577926246796926705616751080511027938249611689422156125379627854802570513886356173607241739429059380564263112401431232770767601388491259148858457066241301928417718149392467890920915802384005514536823048604614839585775649197554942834104135567481900740008865472311406474806539631645170908751437977666143847553469985590512605551882562985288144800142245580350683383368772762273757529346124338168696734681947585521545586577956558702053590055544720571312259244692497949207715520010455943152688231662371721562512972694147954327061976025484114439100959574465438172474332445297634089992925440596546929440766902284751494076862179769380133480499376135147827055083545099699073380829733804287067556878525709935882958431317456155341922798618178336599219118604838172043375268030525613912431616096370180717839805213133060413899337866289434449466753847411377267844955712951153933308627457984640235377776842983858568310527502558882979383646492046183866487581931829768515160340543849240578438834254952871829899511359281029288311836643690048448478562875591010350163031328168662860349799431889118638822060301710271650837234646440585278833061771526490038895805751105785462835179274073822791197987571042965280135786669455071947760207082674186904598231840651231259017795163189854285877526028579798859725011631119928399041824219181276747333457766821513064738975860556855408704681766632589499863955249974633553413399340083647297989868657660740488172702734961167367406688736813618530187031697371346689182892933840436413238230120632996437836692363048771420122197226154105523100351077833524550908302491831814959937452504128430407597691422898860016662691161665262637900374610983678522094107272625777738644105284235676276243831128013970220623420193028431369871907966335012216624894319504394321873953763557704168577149112140543322337095687886218876848315053979356)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [19148219023326967411440330715583319,17931274447104472786891569011512152,11776078480050447453164525306273714065033712473,21252378744308864078686,17710423707376619377503,37782246776188785283936,32762966897912428909409,21252378753104957231970,454574557099129827499987811,227304325205736502773568356,261148048643691121528820581,302259201400945096052855654,309508622806799682773603175,149916247410133628498105192,302263924686373405579432809,227304325205736499551949674,2535499482000902948804856402795,297431761831569602573521772,309521315175594685394342765,297417890312371743125820270,309506262200084977395454831,295010367804962257611543408,309512165590538525651260273,309521905543462638138053490,2684330103383282548,309517478973484664760226677,411049685205625083615925110,454574999820961199659209591,227304324845382561886458744,215201488548504149936591737,2545458626037546579953897395066,3050406367014830200564765840251,3763492480381408751883483239292,14929438206850606405969058272269181,3763604910925246681575411569536,2773090875319447709643302392705,1267801731895307613629821113218,3723878398533602470356085134211,3763604910924976465591325840260,3070322223512064488612241298309,3367452007324499133873663923078,2198842660623564359710756721543,3050507925786769825484184900488,3387150241382492778688722817929,3367464096582677212973700371338,154205376988860289246282404026846991243,3367452008062711170393726145420,25070326071842998660240619355132813,10385811996361914633713874610312078,30911660032858976517959488876729231,10385831804612797184986214895866768,9655338201605126082661581664703377,10385811996363685593209149619590034,10385831800984691560569015720629139,1285031178231328467564801839434982981784468,27586226269962689948637972740592533,10385831782852132377862097473786774,27666444769999501867644804946350999,166171512392256818178519709904724710299,1677017850620774918936840811014842334466973,85080734143412217483360249268320097182,80427056776024415013560139935677830047,252582202618211347725894808745542833056,62480856071776939824895220023915402145,170815696462810958961103348624391820194,236630168356864220158076485660740047779,81092481971254935984397990439313691556,1137485270148460149708113390641609541100240806880367525,1862195270825495546350219243680998410113958,2047276970872992794462080428949388935320489,8251929142703912956363930699556066895032112042,15701586870856495112821632095487753666037076907,51628671865914295572956332138899997664325776545005832787088300,9277850542099568556309740417577416017901671341,769333742024239127397485897203254188401755143867225006,8337443291960682054779260546855089463997822114739210048431,37782318835974060823476,14168720933606359192502,411048357040051771159663546,105189091083351336613106647,862025169785816,870821262808025,4100156549409553922287173489626,60212442717119233348571,4139818997736120915357194605532,4238854200878951337349124543453,114095870942,112484799455,115170202592,4248709354123799555275068396514,116243092451,855428100019172,57408537617915381502950,105503970279,105505543144,881816379085802,18301332060061741896687,10526844740987583644618027684239892533507675121,21252270609532316177395,372361697308260779380495349,20771366359733183219236504431645686,284125609596917604678521848,374779844185476006260036602,413466946621105970512450555,1267801729386442289227089204221,170159033862775497939502116615264031742,10385831768338971542003226396742655]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 178549044677204318334369000250078251955231754936114890220339814479378210043952910853812377216189242367441911268421759721668385297764566679690033432000688984838055556036194009031463584556376549190194930441528812632060644568460273704160415550255035143592751067916183234935476935959754516437714414219236737934025641770528851478307665089103713518680712920903963124857605987979627882828006197877204512748462087952997878471126377720740439442636338032588450687906888048562982894488768183781207406107249245287014688256419520723987725681292792470293774600239039511381330461865173323583595919422117592474965281903079557248770988759414666211861202574591599093673025951717308698287110547885809552223413572784659195828394908490692550234432276097414371829727387000979495349232441385425173001202787185593133136392177939513261096450081972818237231466615673392791023175179892447376103302900985526274320343743108099891486344489160912925831769857354521144126780673856019980777456269226798507461850610236221567298997601718079160333956701406671779451988044545993652795100860406485342096384670789195717436855629554516908497269621887666630781865485726605438080722411771624066165671719754195805188514654529535796779297309181141748271679695245029837930321471041285722219733266566850174447049385007841733909546642096544666951140004166646556532113937504665735220886491470310387849745433288757039499218225883737333743799229720944915466254429474925047399851744768879953349663159592910601115653039176408423529490893738963403389461419815379261179190135772138710083074095028410182283475227392995294920397969937840832487074913748846532459387595654806780968751950314956741080049093419174290914217437160845967028826495321247005973294306486824622806702954731178764642970731720446118788243778456111523952266199988261765930097258978026409306261069892384423102621312198354288733508238639901805745624541450871918827504416271389106344238114453480678144598021091287241734565154824818848978900900119431223395610640400101867570437743358477225919106406565289495798890452946844105758172873937942669151408600064611093325832394598483764536831005673969738147419591110468457190042400208127251122055050012339309701164694525051590499090210057086371712852204636414019040756181987930627468057434747503679791735569845015986959946301659108387812387966435036989663804955304380178682942911448091336334450007242421507333883491432086218229528072656460658466430997055960323521374206377060591647997221923608132197077779586578782217824733112932558067953523535153173198979373673161790664478082971477060142487254342764126876070338598437531797488043810851113005471075112763929163354581606084795888564608540606837287989025568825823461610131712327517747694059702134964037066784846294686722617732806291922667564107450013603750206688556925106092774683345001783431381423243494681636786621750486836742963957123867466179652467185990384201469162578283111480174822436219844516894577003479034108135813562755918523841993842027009430054105552841295082641739252202489731298012893076289886935331698795530497383669693580610878535307495103799579406755179926464171778573376327908522920727131370413549629914968924780917866119130899483805624948561724835999408857567822279665715840052)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1267801729533547834463727801344,15253956736326385246256665839162372,2178989671221185655926212678662,9220199618440768654019442469810766332316131360068743255048,33588938105377438162141992201114634,388372021411564472774404902934098143499570343183628602451409130511,2069150763079607727253942176928120731227155,9220421154325229633909084579750112617091863441476042773525,295005056547734931952260119,1242249362158348048608959474577486062730125435912999961,3377206820907235230660681815083,67133072907567808926431998417259746349,15210311607418870057258493548034022730703459387,1176138159196768888367627216917331720426561,30831451426673728890435802764301381,1285052447826996371510113050803092184781896,2178967920002318466647067612260,252563705030902358955804417944690938983,85080734083975371739776791541396952309,116070161852074501606364408,17524952740694158306053660538197286,28052013628348236602333585317433480581305832352815033633958683413473809705,3525804362961725544479736354128,252582202618211347725948871730133095761,83084944790784984653429940095030416789,7552796561952690422837896170332729802402267503991859074466,4522141853204436388,10526844733674882744655597348200737998306694651,22717170354138705659981423488685564,54446110264418323929355603208058292262872600598015]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 80120016991928324090982253584711807355657891371884354183770539543984183465751168736934050448038821117991354874130175618177215356118275034003487751661420622776071268517457573479863194772563488000538809305606999358986495948161257738818762441960231621182184620321834390485861181217128863040330374662722483031772685855382995091292274665848010778216911061913687664883726199408919994689065223143988597829539589944624170491838511114167939157928798043147083081112448968432444292372204484462464443535282697044692657934302230019817595477549148383794839012568617804509135302543967045437763155541603651728588249439779808383948776349011642189194652699086232593152291513338123255122918619565145299685304021065947304130146489690154465655615482920773629546495349602060885446279784305459960605371109141901877087490731879121666616188975859344432378460890573765405954422965715759188879663982471123279261930413480949953813722544603612324969078504322679656801128150553974172574816773836795686170867704362428423365761165722862440210577120887797290580192779413327126611239054610226361451976622400953671875868947091622728522541965937434090780207863923366529259938063468950789128075191845815308157791485261273711305029539564045486999468880500666128661454495106904659520182481259549526712375706610813140906845309241916021763286255341780745708332598964745841233802783307452556714179231009764988737626126019204092183122269343334830499740795278270334921419696044254062123288262117324813485853914366453493502286172778929494819252375530781892004839845049301142087683876807580902867854681537070519340166414596370221686287672049145603224974146427604443544841862018382282427307183070400402735073960297481508039517552105076664106620962591929863709298586049205240371414118658589630687345488692903348492452739166630842280151495511756448348527059141216378042125558528770121162099898635594629453211323881889847275136061176288052359264163275805899564870048929467187907789644857539435477701133961393304107266693340133471255691586206287697795149974422984003246468903950280432471872408086981387879876468615165250346625528778445517968871668759701266884629693507878816405442014558165349231045627893185174152488677440630156722624615221908093590253564684355634725025124408378890606402871162097178614090655597076140028374858626294028065407961370590599494965689332926387199231476000855945880878226763683817202132126837674110418694891606755561816735257102127416295072767206767293327495829813673517132736679226705633810833838985420185611589429826035290241858475821258769051082909323189014126906512886655938081995587896207747290871956501469158325501696333789364649139254653756271611157309958460492024543343649498722118401396469397136777380695677135659471458137860238122427887582587566398454534890273605660788269863512625511571921214429748637027674917954602679841572063598703239136046999108772977085405375850324167721675789629451854901984982997224)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [6646253694387002422862218475090817244656883200,3070233958939589835101693498882,2281338068571817725767095456774943398319619,2178967917935382410466123732484,981848502945294473942712152441031682469870866385884678,1238057318077922088644640560652,3367348039703832116382893659672,16949263332256889444525276328842952488480822811,116925840587077580914007675220088309083344738768418,47410067180880005301256864915520444629331960628928795338495547,85080734133505067882644987583461119567,3763492480381300665494036960862,1285015226278672187069309612935648654546547,1020713114463151649679745825178218101765048812877796996,2535596196067048590888668550791,2535494646445198453875097884307,11419250267186086667731736385793298823839635096,2535523666421820624036158658202,30505942512520507732440383404955291,309508622806808479403759260,18466302039609634633378643596697955606012516125,1285015226278672187070638030728127061055315,1743213024845699208113262319444,3050464403865959064571574146901,1676988606712441628226668244671856443545431,1238086328312591690274609977177,9244779436511884361464633271527942063971581416149344737125,6277580694689400952168912952771882825763432486860017686381,116070899361494499922040686,284130332990419110048716655,3525793483219698919147957245809,67133153918347054357808977606200678260,631628547621930176396239795183538812901238,1393958758249127373248286516759844243658615,309512166311066083760953208,2476175089826243092169099007866,1881891325679031752499974788987,3367337157157936372267916515215,193441414163295580711704474,10526844733674882556471784349078761785317414838,631625224633317973170460694487459376158647,10526844733674882556471786120200415230724823034,77102282648157994561976102751235102717,7699820377753028150808113619948598535960342760477403535359]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 3668920343160724147317559275804044322597005475106116268072242130578595040159798222257624141189134079875384873002703176876162143873320369164464062733913418195868622698479926514940509974159240649596306073747856574593441871842744715078537242145906729581223873537559839116970344887180078303182218868400438746043791251225699548092220391385627463528246586947160997697570667214075465430086001677349375503453609981976475417928631892829456961954488213626732456025914630229162375256188286254026697302623191639251713588437375949153760530193375836074761701402415644621426137437620380733065861542233041787921383906145823797319292482318799855522358324525880901473781729213516599058014369930443351815359935030084380301060496957729823861980596936476737568917727197832672063618467794484976947054527956077217087613492378208462350882628563339957284026811235879607480400090968247155445850312440072871164283064641527509326124091389965653532161837828230334534742216147073963126689618183679676427616567791331508855542915270456422156997159014510364866500588670770890827909823768151008703791669279018098115722470841313404710133198538435338642000923813899554088836202218554651071076780996243060774046291537074385921761360380081035213651565507927601161913193875331770746832297535307935986468611509777697916612431863429731464589633928530958219898619817465710470355172711023793992044929807605572895871424732746721513602421780826460440798104889878391232734620938588456382657259635507785446598241666128946328797551268741845202638620432065421258055895697321905250381635440050053087435456328573715264131263757511604823109754088473383394907763583434591572442098678164800243116195029173715305044211607358717019587961081480051651632245516842163920377820657085948895172823783685697949124816315589410087621846364894020227157093896381274609400108382694286980974212372800369645468612224848751043292081148474296571092070658586061859058661590626041115845102217896184709838893436667590866281758364164835220175631376084683376345697647580385032185663766388039421589480769173261621673786787712553767806001975943514524439042517328605641210834493233556944474399782998144682904434657720822733571710804432052363124182022455731303831124257223842107510999387910711788394378235189654287275084897126777835156844708278493613801244856127012707749789826383521223675803424255460425305981330552166351269522393427122240899948091628122380248753544508695283698959161895971255629595995715485757365242500367535175796724974215363653867733332315567484143067582871126758480047409837166021398121659293215258914578932120944292071702937415378824783945061706767428494217942581545016006604819429989628973360114496625389337886529057700352604536217885913302463253053753900485118347274602361564806197859533872657832965589698301540774553152703968958215838403695016728153229287674133922949088760703385059654230146628773037815910183376688994968812270737997685437292592138779788469589532848653554190739340366609995062066014092203225873198414566340)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [769300853999631396373956900452378515747969329397553169,309502719848696093569079345,2281399217846599316945938138050786780665931,921978084714063846612433691831486532173111247426443343,83084944790788612906394100706583566489,1285015226278672187069309612924653538269422,1285015226278672187069309612922454515013930,1285015226278672187069309612907061352225100,1285015226278672187069752587012589002578337,1020712748953812607229567460150998492301813704987269546,10526844733674882744655597348416928372606523844,10526844733674882744655597348200691814523230661,231610241679798704012746281847809815792347658098715492461642481167489030740441,213509776870756652414028911012114956877467225364744209850187693392961798461951]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 2402605743760797124250903044292206348045909133113250573728820602316029361179709153972712422204782987234537716651579063870921366281054043334145342005897111956785536520427887732253476284631856269466906656503712559980435198449184954130253833441970181447143008510330426864897486544970027143652523378240978640099333583195189855475497587182362124676689235076982796626878904988522192409920562066135646705690218030062079640117780553041036050859150736480228804664909857593298341416665068622022130817521609733098397702822873468521708376910562177770527980865738935760794170673106116359084961709848404126343551212048879677200869260071731546636976630864211378306634695380504216000384738829869346262519217435717361123714233543529514892813593600898386862064777537555412776541669369992900685446191033144329877793051296330761296656147514870008585661179582716965188314648906981687818430680692169920254301062090477299802153473569257837642731784871925624739421187548459401936884826586527973678238420361340959013245556117319212348661142891272885546505620405622867843175630125404083316207558065978194705041749424236766333705157696334970834978136464330058762784293084659149433235344291781277867751652196250313200648207129067593645412253399375472730528825837657797294948872914792514660802498476187944790084906719726267665731874290717791861864988891355495984815099739171094423147427112954980220876018885081926254920947537007331355598405300249753491319071821043865006536545340163299213899026431300393352143675389099080646205343662938859643989745183269290624224054073223340966437076160484450038770967786783557936735216718830825313480169971451190631536365767367832479325196303182697829363177598389654456670599474003099082882005435565229459730524810800800788227151037547031370933471122614130802490504574675945696350368602647904350315365611210113826538402571347509312144960613093251246068415660285895075041788391688231275216158646727857825390588782692798948808810018705916950549069733634427767815912454232445032833759256262767931381294671054551108220393993809203560332632427271804459713726985025636624467445635313735165231059563218919029452482479356034326615018055318370186982288939862872845727269256455346427299626812191915630063435577423641472722632312003881381547765029144277127345975225105654378512247615102225647149610034872333353319555640883689590211334043389351204747066481884398686410478700802559313836084222563879509952355521858314100579736538414820960553168560866326161642780631017921872635041193860800689136225198955763296535695879587389987783323954730042763160444479326772738915444155928765434113023539341957177129560103600479303376894893997151556981101367012424588596751694056436136565760183091329095231885063809049270366430281552429207626307968992416236743550932560878935699304274970856613275503131636598100)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [156862210239095725960609083604671027754,309517478252853749068028491,29221804551707462163021,401550521955613138342799343419222373586299009190889661133440834130,1399403276607303832397080258379456782326384,265981390919109371695749811,30911660032862518527024222683061003,21252198551937204509495,170159196419199045224942597519960857404,1285015226278672187069752334764830381464459,152338674418424285179173772,17710603882151261395855,297427631382417263764954000,2535567196015630295672784575379,78926664152128505510487307311990633470035267050399,488424627460182234396613571,2535562352047057548636681296836,16949437556829239891407908331233542660706687946,309508623383330812412189643,2208715956316617501484236135372,1285015226278672187070637778480368439942136,5787194094234175596164886064466243118007233158078198864895]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 53977682272967305631863489064196461968906495732179426411497175276890397815227430595482962274313079623637499932418164774466657951665753694728331637356026203386778339209527185188837877843392240462677245346628918659841431819363787255161954855520427020325596654859579506967089824153620640542071324578136312569548203092036828145372362963887696830705017576863736073855630221747941346905071840885035285363672862211304037147023693522660151370805075461521160117615053555896793148250818700333568540065518340126585916524296704498435546459040143733999741889171908971305061466744840487073139758590832851401472326735682688452734952783038152855002374619208095294395431710202038488981727681699526385384174634154595816622321850221761619744786257922188178116341842946539964082189120174903773390914191686634803255218445537267834742211006113605437492042376119985656063730433081520963353309451650644664763152738373958087576232106648113123226801440693611846500603169000693156013463409458404767586863190140321997145052724206763085876880512551551104855974401331775464339396288196714120165818518597477532027569295262084449718472972426090518164258905121504262901190978486748276947323155240062758391846906875876739224179983686188943974696407591535230802680756075299416127962304122636874759858042951109787205024861258967690620494246892499734370036655545757911453273953604583300257242143297517897027018610804816906633741058879095242501651073947913645495092429547968369136560650988167658347968367863746355165482879878947996837027179196387023453576207618744662603656160656004405423445157374482929712458924099729472903669370093882377350610195294693438876450691843376732413042575065998884903707548753441275957127840743251005499128849882298203398510067191588567763147343480481196480708665764261194794549634997325987328838702188588182475239316878041230176084557591355503632087610004302744126274170430581142185850352859741452089731155743423924609883433279175985222638066657407176520454202425036117111293117386693447184414780704241964474204374983907310071684332090480492733296380540545798516478093736749509418319132831469769438562393972674270430575133789467551922518744162327344325857642070858666672897320254406261394208666650304282949628065735277973847491039587181535680409454682932241675432856033995020473041983872438851843899252414364356619808920745711855410599233863109455998800129409094085177872602647605333784076651834924155300521643841780688063183462983090719874615176950090368543752677386520316564574998553308220727532049510682484270481633156400903655581639339912713219460498045915114202386765933675900352284891792371341525258945749909936679426360170101909119276975169142038142721988349922863255239662978377639633914520260750584779922264221677565694511879563961374942028329653295272408733122174869129552638341634781568148440939634523643768500860975095831885)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [1109322436390870646736185482280,2060125674902756558478847138883,2337458096429535890541951343684,102313500586338543408890847456175357947226009918629,156862210239095725960356835846049914044,20770425519265781628650039985069245,41967201400716618804617121097015766122600240736161050205673113621394775236,297427630301329053899775174,309502720425236021985828039,268414002007239020250029257,2931567750906066000234699873490,374776154674522877107854548,488424627460173446358621397,102316533770800472852086703064675148936303837076695,151130043656596669495827672,85080733846266708632088552369308720345,506866831655916803804749696298055458776005963276431176632764095711,20771326787973775263238177400577249,421299389275305934471601450617366054574899732169250024879414893825,253227345304784873649711354735586598147,475117587944258078807612677,696981373615817339214514417382540073295110,47408694019963442410050532580371173145676185059055363060030735,2436527156283789456055804386577,9318279333056676309805215079730220326181187656536713747736,2535562352047057557431700577561,706463593199071639512267454341067937686200113771207968,5575850607916304217486572216927853314126961955,10142046701404609017966463078522148,3065338324659775303557063950564861697495428197591500348715,28272734580053552735930942608375221653674456147871620750955463613770161452,232515972627049059936996651543208313911009736215280781401724494619553269865792,706444591581276691109695035883478127504901306753801660,421296576643329908161534817512356478841696579094471905530440637914,6277808179978262040526899118243549892754120819874024185339,156867971146609380207297693746562227711]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 47124298555408085974970488274902324053920714351291730976041888774184509460697926850383561459267282174442860571812575241405077640621568286269115675136439527314831263802220092621752916085363730762588055453806399258175302775238480093873270258262061070171345273655750770669846154867736396033050911036220477465323995767862807619918720456465508277224725260427829480584555998000274687333363989767973931085330997287313655720506921660839397693622785869084747791788695401905691597340431575672956019858966768316267701522698349775779314016312505378498916235455395308928887601795770697810189702818299145852416981558828951580221568597060416734013053035125259145404156627504959450122193729504202353123059516303815503698083384576374401362049653879556867124994749607252341383753989856466784570142899343854033170490812347147472978012755750717123962482871415432161688530307663309823927040790801518494868382742413245230442405084752632983982089914059085239972574610045217163866645545163412379981424433631547635498416730013971160394182045040109854776532343485351567678740552387721862512885856197531688187370161741464092403516241259649458798594721993501428929039583496721239645297258206100437322489569147411905180602373089119100601185850043920861131433966651321432142222043350910429201101837756959289206121517947075202108031257870776717552891982225606527611027727783624070239473268546003913033177500821826966945277904803789136613279182726522375579698928012474099688942181770613564513502366009044970994327175590971734528824316738871548663949900926442974832579693930270995160713962498155313709590009687423175521623131824790827892821611345969877414844848949374688371693825184576709174816344239241205192732949560340271583486455202940702166685919249722199149968299912872354803550998263812144331353415540149078100377025068861969093425138772691227757690168644555917887571612942953867552063346847123931401506512146839375942313167021031819913140365153390599858582197226091702306158468046575878367391470149401083953088202200001641786555710832123660210660129741555887483113778164470468991040282433563751520104515660624538615935517131354543475045221169788441853917185466825505241919132579847730309991709441999866770035920977024161890036695324078941113488638379271525662234406627824746198779003186265647336206639770236821711740666228085437763734204033542232224622283531868340517689193498642146208677149523359921680264207353671898157515983842809338210562826230643483877948097076540754570492676947186040798663549950899201808156821511220724249566781804335588731079905108055685451316538238741237749057381885033420328434140615766648152328533356168151509127450450939519317824432312988029191354094642387779053354026262665047343403943316882190253393175559907096201232908360728585030358181387454911314732849434080897753911783607786273219157689632581126214877912722753266406953706979923665001438866989)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [20852733814431123336610202263772675,14184961830556341838473544817621763528002854536,227296503047535763047472882,3181543601613002409038707894371811441913841708767709009846665556418298,1285052448476271163314509873913314495323899,10526844733674476908291802344970032990269529881,766334008664361885497706249940511616317999349639307034,116066324010511269089304347,5174295620926242056840973401570233812857282344,921985392043817326920664259394729994393181223484284714,86235912058261314832607586849007065332569573482335,706444591581276691108883739499330584948417519938232271,20852644627132097132909293152395217,6302328108632116262260631696993534802142144986850469404663,1385343626407837722917672259233996434666253237764676417284529377695080477459163643298007801855]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 809730988191378324074384034902448615984254256801975167810768833268843295988825514724132356825474455530138414639959169021213070274031834997303782550573507313713370078569933045784045347475668107741014144652333106333130588326475126103900388729778780469463006312302968137056340913940764304379862243836097338333345075076986746831652959462058328862725899054340044316347058773006864296799195336173108197634194147858311794432547902236121138677295209146894444413372196850135324226120355851145768186115942013644176454033744658122993713297534974277019247747903236670315699284973129358767973445549289149718996478858784659683406922323388352855724436581033774685048104380751898303038787583940856816658084192295809995118274077573850655886838145020824852914868015617209406557148935803630129767181816214287396725431134533639595358766108486692552491092309552681546858390232525685496402383803916127234907229821501883318038379589862859785270560578268186377422806580025657694899741885767536496080337824934610135620510518558964240467222944813132481717663927326800015541958833153648500165093539924218933277940873862578077366090553468395239011155838431568372014261050610310684428466470312898714311386117327224682181461303170175355128321442396602691702625900116723116291597597892848209866597064237271325316581647720449545277890337431349229878537413938371866334116027965606702431668353041301606075490614796661392100719835483515443750144357303997385520724667258906790048134876114198057286023912771648613751102545254615684738980138998552191989547576354438973836459822552657398223494985498717064124014391418531478188372808917158990179621767367902600025173614705546906195593731620122293204885728377191490791786420638209160015304961497464559327336112572573986537913431343426779176861385739934097294892602540382813638345794628520063482139210699570375486580163426831790079827701573698128453149341980630596629704735489302819133824866402006786899960609997587605463773430612000949815613033138341594638367971686915304572587272178174671808777401123447364075785570833692867654615983415499903090647572532321942207547757094976063275069222723359967902477693829829838454703281814616954876310898289150726974336556460004708875757688288959302382548229747544992031813973618710513447527562876038402302953335801475780541243248427600399241838372192364234842913750771865010304016359212097362062766203958352875377087423322160625303868509553277705159003308540980935652011532911768448557512381080454209650671443355554546714140431149023811095379696189007290519887618191734876642957821613552650198056211585613320959003997555640499908965377470141979333610252183011118750665444655901588828915440760181043715393774472501398038184025438292981242374679041877185369695314751428987033162093504148486359304493009692267252915895497535094873533)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [46773628130848641391135878197470403110623104360613,769327164865327009806085288227705131783889788427198637,1285015226278622669467443031758891043840267,252582202618211346692714995640475738419,1263250448292396831235696778486712556609845,20771009875323717629356673586323775,1285015226278622669467443031802875804017130,112911528328545925557368224169977064807858151776761,6032549037640653596027010262113727855689822177520647823871]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 654729060570724259068234895920118381166741496463938386881156532246876020311225123648515037910099098796325676074791706438675889864619905587260123093666944810287975115796580031915134085002536754647491513609877359330412299907941591320876741744658416059688593576600731662878983430300455703302980059111589780804422600343077737092190733181351657089927096212593222756139839597960110117935140391778235185826080859989430667240331522698353913716956115575322231950007576627860065432762788700378049520182556479282603442426810559577752892721786027980768931608583900678654088564510908068375666937593927672092225805447165320239125827252982363325878107077107405726399385161559119251260031764798076775849191051128978786895042404872648477993846902911089780656019659648633977194867364149741696383491661065957435006773754226761313484057366173581513857272526015324450339661017695551629948752055456857111846590555780997538869561359278521980262033864862532783168188841758689062776394744347526994798890850341459637187236235154572185998395172440474753635823687711765493553877962513813149112854817688553512709966628971579448484058447310439661831012427264541596350473520028907660278869646321914684677617720549560796230790293249285413873713932237053864027367794801997840669043976084966392512004532518292939147271029907336928000582622757636914023265594350293659036273613331825215990624159088685137212768380123832437005786584369813455066375534096639515491756185703235932122852582677714850678899685105589577383344334708451161074952354655881620802361231673866640846597907286748180039268807003881651036762690180332386170620287017446351317468560784026426711948674007843362303244623721894249282894808991670226000892603680829582179608304601071492845244295354718174282944796320793795235965894963514162560941771142144641984744376770100611225411391955651255024166335000255353358682362900701888432600222613658054834479032372533185897893196089341604615637611999871748269153998629819232030192308891662081314469630084200398658149270758189653799253847752839227623903360186743865200822115657125354516919487571385245165900049968345861578847001854682009718041087823311508455381771096516087753966471863788596878859252898909730925558961563551829289083123857749699514691684193370739177298185617780827497319344113176159901903083017961143518178667804571824960951696639394633466947482898675135821321248961489704383176934499624876080548516182462575543955964070689431334789753174837594955278999823592519776839346045208566627032738432181735161431595722035361877863540005340871913102723502175966017706273466001501623773287823904339995590017146524698163097973929762773076378962338701904941567979049859782243895105809666926221492630808026664358566859848595165530948058183417412422646421530335963522564844358484)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [156862210239089681331474979462755279578,156862210239089681331240748301666902761,10973251652903345208305038914443177302101484270,1285015226278622669469214297553912806138613,736402452812465804047648260544064495918369082878878517,11463868047271018917418828406060471974785606552,1285015226278622669468180973641010410054568,269892679687108405142395024550202989523151483202872338338467439536,10526844733674476908291803082839820132202472419,8144330666002877240763101067152120666373019007621762370998383314855670817196041183253848734196735]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1189326297635262354066998278100485077385184101990066124055105639651520708008779484589936871739768941728798055147319095095025577025075602587830523259118565245905805329704854210760415436780341297076455362967013570667312188209844775396027684311395149744002925912656278154646087344668749501005696516102035505884439417482148102553904121241396246472489932536862485702695125410203848615122036650660647012919068803528481228435547764450826903643247823188419906360465836896337090981368196049087570775619923176248152740928923160120228181277791393655978716069763196109697697442523968848016076168721679746368573205803080323178302552433165360187866963225541270152664822143504731921318193230514926069649192341836134492458219264144493378983000607649013344679248528995107285563731296866408881410380203606346643643690230332404130068390876434096846562552847424705825324482820441596538293959002662556832773245745926519573706736007285210302496630960068070934103068468994792172848874110552956928394584504885262881304271004516718629373840074661562561306914397806228264410965366459341203647723498903583178171778473079963132166548521216206856342626131514911966520955002585496640925354544459781459486415407682983692575027104811084248304412455979031098940218601636123352697460849150592668617180829264873821439145041730716576635824351821998000133227072300910677016570644748517265151789849767961669622643887751745060639035357726631426133553595648618858778863218541126714518950180394129277473433927091574406134370308296649882728681376020942537154028221758802717489832964434969680569079143018174206874589511970591832785798023218761175169444312670041381504076678510200541944178746214913241508075795455967258562385976582775088394449537374530738661311168473818200275362320398004279246177822323491788985781151720218985289830417347056889589446765319164679270812978490010066923671192231363826381229586581540268503149275177777469583643019098690034749949996077362150609707001537304078740885980808111759408697375204918091373112295491276415623963296179277203394948383902034303140060565695227684385583105195467241993930216552433828773517187953118840470248462003012083108187000536435372263175881075335832708012904646416563970815289970304642142482714918440580004039846984671269669377894977367748562692849144006719571566468514335186379356836080728577084891008973551755629689077043133981585662072919085389915416922472040985337220175406719962865992691285215782817341584331870084003208446872341434909842198585201753654107606844880146271412324369128744868655999446482912850438357199158539661923337814288063170409975870800320220669177586130301610225993109491464004313597385855658600659217156664468398463859447114848187837695965238944926053947120662328685072244657954494731437690965610631950994112219853317747866669317946896)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [285327155511982035195683995,19148219023326377115629972009936210,47408694019966365413325198374540604976197901876276880514901363,5709671402690835438371131044645206239562327413,47408694019966365413325199039154602868654952830404080586876311,706444591581320247252660916006801292024832767965423081,137391680753838549437091762512277685121876268738028,137391680753838549437091773392610259818519515162100,1399397954989138028472546758019419527341557,116070899361494499921815030,1524528814457789228832626393986128329467384,2179025949326311121231114692090,26063205166317183366342088989204442240349730689538626229665452494512481791]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1016426132332908416890352571233195671560570507698615831587734727956887965111604057910474911026874839407840563191515745745953136407589510286687857536005253376722991366100258781316889923343029094242254491070974699940087417249828355833397291995238716046661328544387866051160765025176080695187571637487143906885641420896241761377918133518127086070307910236898181527185056509966710395890209943940030083136892120904400737535755268519839011970994458351549869191801275265146001078495207381622353008378880007972338604758874280688241561023000494093394801674821540908862026910178638835010690583829510214026066258630799530892494887045639122016665692058658625779608545496633450419744095837400106581050463773830489797711615521327551482871885237963845164128656461687373832278194163387577988545019093583344601079771294574692681440782066977052605314088827001348267206729063048918840918650862278715334452764169747177739368016594155861346907126271724952904147865166605704173254396856361851680576755357046080264898958151224655256006549583748549519161738719857848571088902783049556710664134458792455802130226377042344136808150636466174421522758927401525213887972081367196592437003586865438698508471533684274820501846421021984612032378614202508783053378233407253659265545694117821881935094672483589356369511278281424980925092997585586890496604921549964974422712106397960858252634454870555503864832421418502384207871146207749568671015237432179823789484716928088957857040399509018119494087048175764860380283524795005395729611455676926776701215142744246401366105041171807521481856143497256350210938376791749507742601181619507836309007328094399433125587871636117564998991974061620868893233261417357681340035494810907492891542599554205202371742692822330527166811952069065697457104646667518654938159604416085716694277723943844139563407909103662989853002437224123983989458916000122309822673759118914894116324936270422683660026505155514158211889372802150102534537200672636955700439516691908973834196913582058323814940945054089645127341875298145080442466320312696409763867786671233159464843255730710146589554233884199722484523672866636924051621512988907558234694348339619818677406789220013747439498808206287143320409015449256852581872787540968026498976066535319093339810856312636112848718214724547316160020178204627580191345136134559267767925590106446981640510307542661858390872588606991378029591954675854564495189206455504320234256439880502674308778279450941489060859985649250646686185072273466780309944644676737983183415178058622205676942336826290351312832872621926639551524541693123699399600698906956976466484922165692022280383748357088437726774093333943370175402159644645596468220747937640119087595420668865536639260652341011478495111232576246731947257696251800931205320211849884985387725858877092720803894195644858143466022924459948)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [5787194094234175465490475397455924573897524128105791907542,20852496040465359324375874851792599,1285015226278434467519671135882685621102298,170824945677385013240827276476942280476,1475779287781467531123265267624,1285015226278434483236739862584188155619248,20770772148514326326778746570696625,2476146073244380346102701582265,10526844733672935395635860765865317195464992730,766307698646377697228671691241931166769040055201589227,213373039630499896262387636815534239925353186910202317292800680618752114849495969388455935]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 9016345784092891324014053896634958089694915291372191832617064365937952031837893396604693516516045669695735943862750640704156699913776602572468318261972731878580663719860601275984260481760742753802780721923359335285486548964748428087627651361383517457630001878368218617900087657894742407397377983463339145965495377008367914054865492351896917821698484576879721380969506381772664970763854007494724787449687311289377400665774786256111673750977005921787439735776238939646679522521628715333718248648927903610993813142079061002742458944103599540820656910818994237335243019794734965179267909165688352681267390695094268281772939319055486396080329580265845245497642757402157863535999826536247001820261690486815973869193596203417663265496833343231330849072864176675212236171838206455328479506702102673428098839759856507168228760392254371876821976794286479865711193804064665936002004096662823205264129086646757501633065806361112077839680818520974234289762566090027966168037720830604777744068120777366385373857353932235047844303878113533655292436666811636146012982833281505331775684773110473716922732186952687814711717323145365287701526456569009384309364439227760161955626490925495789027448334652678620279508276313033713950032363024736363009814142476378926380241241773426940872945454686070963226153209280818570685161946229665475650991601176204478964746958225702322472944626881261293991390062363444887850153971037240266735014519187568924692617914635486233350987340245902432603472761206025739865705108822591234944920716389602167851847340561249012451415797765727392519076107943664425475431698015426745266235205109611801132821788317022695080302651178160265042850838227017442397888235763582684846720150283199065116380579102406792683117577490094116190271673299857574581633686360790143279301653476985429986230916244857098533246267233710393687762687617876549762395069757345605887092511599684095081610371429368205181679871573519293409740176473752894248669290821729085222853851366694394703439213062259077871470998891277872038510491365830800659047398425038250736283155650789983331476269817669790728392170248079189676478302617580411218027874746988660658085783304259419048556305078033457750540513018822072541032350552253037637679793664914683301547670954343772821305366540960882589947232820015109998661616293118953271701013901798208448027259875411375483311779824712721589879306872223112696214007881167777475185745764102112257773313039603503874816923769575757793670144526971000346653862728122029947402159823300849709573464179141018284773946133084341561529624242266619791164484447656218042627664755329191184094158541924703908228114115416638264412096967748201099645938407249058851289028441732364032882756044654496165052323536707539154756070693806599404059310450791900236863945355669769651462524172332858776822403300765086796726166665432192)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [19148219023323572688069230918002884,5787194094234175579842632269617422445615576998412762900679,59622146906759185426632,1285015226278434496534923590090539374799210,2060125674902684342549765581216,1285015226278434496536842555883960503429570,10526844733672935395635858847187743151076731370,1285015226278434496535514390310653415713260,11463726487143623607871975628056307847433972209,9220151726492366088704685795841582592334922353373411600885,26063205166313165653411557791664676501938892689371609750162840416615721471]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 94820007482333687327740177779201742498931209238443515116583213097785963426908357862582398125426339006974679897534361427004767859682494791423492339589770189574852426441594101377697394352628106682360094006578898157788715236718250439318711110195604341653754579398267354223280299551448483229322426170898814609932376509507337423536089835683976649629344277163225111945782693742679284843910604080012646083444342170786578103476682966132506401436255630221292129143989634218178805414868396961223521986001805182284846738752682908884149138501909605922699275846485108211946014361764065769092751426567492073705292931706236745603265952553893334129013394797870102308781494840371151716162103349347445706262635514044499227966006274097381259538337861016144045106564849230489787491512403142930942142255945390073066726916598972318778698013984052762770234169931662755441066142811304004732992355863617261614332404351568041255877245045099361638010294266361787659498926337611767575813168661084117203425038096418278434836140021897475479108522585498227903312138742205901478665424679969811020998651477089329233376901157699463994891043724158131280110472834763307964057373205093418957254374074133017108580754709894222587761616483378719161832051888222081408194063143698035317602321481392076791575078552518182387424330487206085326751903360129507692369564096493710647468259555523895414803732698963492021150049692252708872595124459164457531704144416227363454433629576302962936768244009116604081752462489428108630237573411632790029240869420238584060626737629411086615253937832038837250444451969192443344973520626513396418406901341419763453160292269275348053060202703357459197633360962055621882743800269609484509914428479574651709017974862294931654884097417679476776165764009311113714795827162969917657268254350432988184916639349173332271105478487959162026022382529151670816349526414691193499329702823611634580642678046625961734324576454959333442128809426627359586313541873136645709472237177500663365431485233931576340465966478305807029871167649959667870118527214920515885813728941193802552621774234707802280693442847943646228894525825275569032688075647066169836788450781405997363670305910065080935442849995513377258414940872248775896058822162370235693687607934249409776636146802575018750657520633207128774314272403456756268890717546497243829693492188003591617699116057970794026317257104719953093818984742065069867111501937127299349729174688000992277676576503329479740505653664417136132549254735652654624204594701381625384551540405715692564342218608304914038723270668301095952137166164115585602216546431010467903245481651727121761537594717366390788283459977322479690594266930030272646414592234839589287485791222745633482943069132856869096780878701115887602705422515055849513843625317361638189525575954942291652796625900987891767881412167162008671654118048696)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [19148219023323572688051634436893480,19148219023323572688086823104048052,156862210239066711003032538560053799928,9244719547095113650048531562916045794781957442105422539775]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2823512311492481300356056589539779258851569873413427022002678226500175411429237001745729701362072275956629322737634200701823391688220368035290512331940434790489619287023808296100873968308202247840694682202907309474329788881155756040693362061296222642079402182615234847344555849357317045531083326744593677199384545195564364208374022519701856073904176443350350306491881517704291712614039372277919695801844511480786777629650465198428134588126039309036393414194259512099251896683910543715719302093829337003902615755862766460759657928431435033144825289165373900670404213301882282981500769787256190680032966841488967146530295112297377250320783341429055309341237529117533914748126085142170972703572287418854286699244236846174162879253900488871567891833633734531210075482631670999269474761041855795577496811214081848186244331843683699039011587003681138387816230536112541203070289089482679187410205401406505219852207108162257582945788512103724891282526764314205891114851099537082542362281718255826620656585079950192721657444804787207517891141798104084704280229683040809587463089722393604481148912411761418699048935250094384179361911837759423440525892962745938012788834966981425607833481774158236177976485155314841501204241394023153269571177978740478258195434625968624016222815343456639345473793793582227087881144237658638031220455357100889266144965591466137079737810175144619758588111254143339780929536339800924614769464257033523949845669874646350114268768142053869827089146585809126081957681344545517893240707679560063513608711788082303975966295264695787798816992762913319057887174045221706206437506558297554580877289292367720144791384235305215792143370495374389514958988536392229282129224015590076611081419555202678927497422941717043586199235329466082262650587648771458419140155165424270683588187761753956554860127512213076546463226489616019754514676039163212259190686416142609981780512971645126800057637096345876057707262575815380179358006124015648984327329010092464193670845063272010574288561602145063928653258646017371732250560328304281004495729613736260094811126705761538091757376093953362899791718794484707490131920431290860274532551905364546691341992213653389491035561257891884696734411631200032507757147466317641568152594910139836270874183200222435565622313323606012617427947905158467623753961299855953330524872485826698191739009196353669976313599079374393744101199291677738275239478861211975522395866876467180135584025967421895564786849551294339550692737632013282669522418925907478557705365348567971585222674183800657079808130650116638300563163180454505370207522158173223690263793797698717612899641804170006550333467268891478422156799750253726550643130174680614944592457153446790745620213815545727443341631624486991118132980048352381276802822504387828387867693828384228980)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2337429079995553306646928059416,24499870344023634635803,18301332060071407610910,1017759058560679220994646721279163127292424122184657953,454574999821002989960457251,269610677027052084219636772,297427630193229467627580453,1053676920257356856753108290758774711570628350923566125,2436561009454662725303052561454,5787194094234175547164225714698281273771205489001241668659,86238499026391387793477720630325197298552766491710,297414052957236851171421248,411048357058066173695519810,309521021252756572597808195,156862210239095725960212740449183362117,268412524105972108208532556,47410067252717195682477820052675105575813114056177861591460950,297428516826027248708742231,2608817508701921129825249581401027227110692995197510920350004831716764397588474971,1285015226278701926646537933942630063697383,12549885426440403193073111809868230808864041827037411617573046955609378927874554430121624329842164,9244719547094622913880752989263597677676964115304678321663]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 159189728404092465212004919624092849375086069338425240676437231815202251848178333130871966960281102927848763392084494169347985060305902520317993544098719835943121491308729525157531670291693902249515273128145885686251357187922446684175435340166922901657339560851627754552220640462113246052730610948780625923349828260790198964617440785165924585318086752789605921251743249641640696647736458820791728961508880471416908060191166709962960748940859933823397634771879233977697287377842309189042495366185567331168207091151125230176684421795804768337517472225273397084239191850187537126821471255035523048997534758812375916672175736786038383351155501486562279309071929588926793409592624144170467732637074327668460669359859091515396212001869161757564375674774828259107931131270912173133278106394307552029018169739250992998744262205645857155348369413375244665973034256776711341623637823332983609663314145609891655742870369116943946336378780874470848703797418000341542020731041316326280345541899637858229588192457397004170290366490969174899115394467729344108361379103406878179629055000211999709713629571324225708646648924808035805763274782292512254546301369172573483713488188685196660514104532814200409965814422007488525399683750721093810815485290742706251491093457155566566703270758610270075396252780165840708629069350193432476906079702848199902560983303009331143898113621801626020091580632673813730167309312812147503511949375511020761910077802734684237956858234983891459886398338537416264180226149257777226737507974566443542357408335257887041793996595639212036799896479011921960900057579440656858733410324797414717729046630082975959552325513752099995697038140112265500488197848689462460289021153571750884390665016192456242414056316672080631878711445136620599690478578802193182977514363587316154322654273163577510315677049027640935711527646458942001155262880889049346857633672020996927143982553985335379482095143486022952505553652836658049768039406666014017707651397769695778081752873197501147071012778589606667161162993029260650725523234951296668653935123285549912297701238021293252737747042762918226123906256165723323603394014703035646603527914385640309449533253692993661306128488219930192883586582224704734448668823785776830986747286499559362125627542944126183002382091979830104624784025347659777036043410199302493599775784696443469860637342882470691760851546175386370986812855056413672086785288057489435986234127955006149318342310038337497403700658132518059455734323797396764814938188740719804022321612281909444401643308852476618025786443974254361172119218925677075956309296183419725597537632131223127492694253357139979979534657661434322565132102495525253286721922471830786840311548071212130130466201808892789596998613057599067252064505874024156617171942054667688564107529840372719439977689544339071224672402977635442863604067888475179943424556470760108799389275279884207785805)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [47408694052898748253272767307972645148923103672983721840635533,156862210239099356280094953840166465283,2337443589319412311003981836157,156862210239099355689799143481460813813,1017759056018312583978420043488902819288387503023517693,285338963085601844922183678,1242253018678365432296571901195088125780086303163183103]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 228959899054188278275998717779911079119848478493344381430946330971961972199179154402571575770700879262645595474820647974354062087515281948911810028244879242752508374810714923735429318499014104508010157026438729615022555707700582039840180408885536992187743469230779943677954607862596946381843983246160331001176677416491954537919169476239198346770373620871227329823262683349201551827008395127957004590934360955277680681141269493209944306601400065819430551594732468140035832622758944002865145521520891750105847342483179998604833557916267222907073976027552997336950086039631101054284092051321385928795221610087337975780271625026214716447506583359378073055152552982229492896722840563430074167656106112807031289381638224909384179810931844056312597524176912989432265425873995662036536587346316341102499679687695942167178897184304580495343594561985412355393812931302290120865232753772134367265016585843942092392681076029169717764948230374640340307974065791317248050919094054467775161863121001653449335390962429512915352437270992671116049468477008030473802782663281285314543059594360440092384100848033000742760785038096798331466027535719521661760904811846063219203401103185556269305054288786632341018776469903141702937420754239073695950525145897529170172972246192316296531875971527557271453895365379340175087822320015798064328367164984495375711975292892702320208325693846314160325807437461730205132009167070785685653808004684638929121241958810085373352890718237256762023214166701871950241044388441084085949950089077455547938272278622158214645284513316397191162532828215668571048103386344566103192603601264958440968620465041048248748096733594769016804797770151837957652125899536932566159206260832539286682990794655495337068870650254818838591880036190665880376528980089510726753470184165945857783025736408842738145583842494679806680870548213929209787403221395016794632607362883842036651010379219322752454677952415961075154262794276128205383853392345791719568804108395628743889114279810923217425675457161905156794250035148281234527045925368187226247085373033582003316239518041833369674481931658380236916680968937828177355062440257770002443023745029842326651107528692505848818484789790596975489539704589426460384831888196412649854484068370483528047075926404708704067506313484081769606005616819394941525692123288466441547419469482783701741341094882904871686801450737010208007896805638437241004794742166870530932428275688617954207083244316647790065796588059172626255748394843202589222467152494528189061057635576430170710954442802876304939772362367702668900145628316407265499232867738797996816674550237167202136134778807013867301956708249406549122343064818808574927735376169406949860773668603383671026302746846959791795228131412140670910928366220072418372478520068340900174397977441065163256561)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [10884048709328823829522658271309236842219335707,285324794761112544288337983,15165835354223493319100166474837938796034420810,47409282543159062123007643222418899551899270998523111109718104,112547044927223793573017116307029109374929360187483,2337380718683034050775055495362,19148219023327557707215505049153843,1677017851838085930243567935376743604056373,222460652141129842339639607,1393922866497201718997359781539946479513915,11418983439285249912962132571528762192380588349,10061263663228607638869693795463490,156867565290494157673041336369092129102,19148219023327557707277077700309426,706444591581320262540649007703418105564492228392153586,3181543599403536169948121775421311484326138427413818769786123552846335]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 336340079750284883878271929516248945658685238424754870957694587233265247660173125352122000188945596713322800584482808306955981897230296711793334351171362769892718755110243975835099082906441300139639732566550573734329286524522178951048837211541674797674294342426483006641716472210577466605137701607152880081996897518020227432921683009199474710650922508567118788268957174980421989443918434811237641463127277149519744029540861004172049164154246542547129534835341107054375517335853464952399967063905317060988933187197204170322368841261718530207367267909892946530089006511541669806547914717665600358364912573031006640321750215131473858898581030267217790166551582466782720600568361508878448013426350948946570955977078634836015525470654992144744016232900880680828582218773551626677170054165522974167702530707690382109388263867965594785115550826725677134910656545829200228763027407783820109000631816600614188422671642600656111000723580659761636512931118850805643340540144381309671333721407523495677256867208733829357760532502009873684960825235308375716390972883968357577822311327788305982692683337101282356341732736996343665869319557905111474967583823655811356689642765555728829024527284885475930567552856446415152012269016583754840701042714330006956078572794168776990479805952298068439214818427892550176800389944733028423936645568588191400858771203180605496588082757601278437526742308213693040624934850066596284893770168301164656235658873364324144109868376898351747928921773450996173217744734638673296715485036798918065904421585451394896649298346714993153713528154095980130030406436766063216159822891240155386929873968970622472641318686019587251328921293096034504779543583837092541048732167475699798312958785442318559782335645800837892281439505908985626560913580449570768240536800145683603753696152690416915798321466357336584319543216866885974792799228779447901420160664562345986845434054632788601658045655730130631310782232055631326459948409516387119466838139804604570631399038444780859905705169226428633473550914488615489029057786270010913760604106343333755704024694261831929176799995264244165676156536324709810116575101472809886684160272042754716257480067445540814751008747495558527094656093763382553347459350332962205523246169944031833721542685529151278130078528873493411226391050302109123919955281617851598363678667578955172218203882401438652765955625140561067946307735050056776699033279030985820798100610033610696522494237279427810516953328620091543514882712048099288420850511300222823744765277802585602578871863982547908305142288604252486727854274001413771859811864562728585015758463699865209408849648794891433499661741078162877525912438887698684462494633344204331902971711066334636822911889764605870011228601149088656740880381184827275456415040946439608369241197486973792276267136889447455290615492719949921276927795003183903473564)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [309521021180690181391151629,2337429079996039759178358485859,2545490051468983489875835515748,10526953634004347237925182382645542467354391398,19148219023323572922293794936615850,10884048717304191804227317805255468900668044222,5983569056593703482614339504380399692724569726777262142410,1361291652647696339542079956070655318717416,205375137416913823919971569908702671854,1285015226278622669469213576916398701966334,3367337155091774904431989650431]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 58141187807627943734777596031410071047006898667639509128735276837320676468889922321561398794364046765200691118151833758170479696742839026012091395021901510845703940430511714939879409565549086177698515449911007017638575529081440110182545817176977452172538624008762766219451723577579417432622064748775679120438997587349465672430826173937439472131307158651366469087444208634829727145213979840856483818109227037110053609754244145026091480494848092274056484189673146144161909502598658101718691079717919912258703879957847956539530129433107235803536420315897901025598934517465333175067550623046308383557351034503463146838095008089903375141953524609065641270439341421002422554213460971108647017540542719488488163287692511088444551789620382362728811317530478255281330389284789264123884142933149872994990062143015190435081968360341991000737358951366328741414379833219920986886388617935363574626797175555693000648907843271395983616448099177664038727899158278197111142301065415128374882445133953483314159989634602285439375034956656766706490996819777986108821955799588106942593276290853026875740984672393652765612320007409471819715113430520990974112717030528544728215726017791715037627969650927882596887069642877264294553951255606588660185741539486978237239655004049279408631848699782442111197579507154336413492103166770395621126133092287889329371572089061037850908240545748168231405674492184712254139298034889062565124080701688462810625832686989554316094442198945003153894054152644575234150939228204651100550965888025324655977865733343635736419187936411054965029152636716535872748410366726407295730718636203124474591103598056279866196075793235622366504924141961712984132195727835684665548950394323556255413943742627564821604460323418668304593317853613872761488123417747582611000439380563805807168134759843895803975382928740823959226652316095730863510010464423773757018435848457297033991593145432644687217601189584421091485351968215292653571803060401319484621561420215233937686439755318681190334763534277260526314994571562673735093547858251833063729350469568145111727135129078546308017305215432719117767146436274479482946375449255962487751869067508887062816558388865149629374018659896022015568308463863431919481446890022314362923557381873652225471800158993509467326560733367525227671943679277686416754817276942936835285881907073506915727606000547284997059268104539094673829252921081975603465675921269083760803068359873303833217409008435053478952515368798435407092957188275584062546015791989323148824311773768100742681262712125003508419204304037025937267637412332727272636412709968887283303265502161384418433480098434186929540615664401493759656699760840562310028703963958560536954709431817874222121633961224429251773670962290689395835085832930561464563171664068142205687500114498044421793485187000566277088556587159105813269135936327467390182381741052341855661073831675101)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [37548681670140070466243259968218948736595001170544224820097113102201025546,4597059282788308654831986107313954242269611643000295686242635401294867,20771366359741890839132004944638996,226643191116510421468245925749601236163,10527149636646800797054749981468372586178835669,5397411971245466807933381788950883297177793755,1328619227212991190127277620923656485893432,156862210239090890257366678074246985038,10526844740987583644621655052012587566526002529,2337429079995553245073203164661,26063474790467226382797230735664773366043337429258558738758150463496549887]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 2066761492662752249259993703012515094931131808959535660660197879139169497831902986167467304480457805693516663917688964696797670358081887946979867383773880446666166151277836438659997291024123180126309926451989034845831177074594511933842870949248102692824087020223381017447123230243964290465048144142763473961674016395440251509206938329902712099682939270771208170537582101494730115093649266100106248597211117997281287670373806980686499285272936118238615452246232363057830286535108282520555541045276113923647809361304325164054868000552118130296661940090452275221565439881377328050049809420553912125263525635717107038740766570560804346320649015150402638113829266260407563059887905768373366212684959991193947536740134145031431850426240278905850380081885784570322019672737800210875162050539074470473605676308715345032857163345570117314324613549193347808128374819643254864643392267551678821850036907422598621195281671212881669117217520427139665400278848263502708595929709695285676591950749169643598401054326305786470558186790325908404163614371707280218908875094827645512808118206805705817117140206424586979011139775080872500445698390484346567626449308186433153977919759825526012736204478507543228395229514846846323870955494224821787528529079558488607184581181430274296636721022634127400782352950315096371130434802438048707443944317736882384120699970986482455802822464702741473659972509628541828861325766438553399194454259291856206642871631315652464896741942353450656844005375974071761485720431905062059579566333969948057941525090980814851511041254242489261390774691540823499609850052173723357810979267274479211140134215599756007800738604109646836851838225965738192439383962312702949216174597393914140236626091255274328035503592296592714720396309003211329775501272331785491656747872469051328053270087826791602007118160529090964832677300162857320388009066232999457931132741632909340567790310523430881103648340947006593467070551793989970863863277358529448553418006980033670159206443297778539552104031668025274700677965556410088924761507562071354169881987155501860080563115904420569117447739517463341860804066992014086516276572877243892953868545502250953267412806306342088329450983208075306652928029808671902949890890051414116329911609158233300264839718860092683212732640754092370004669365606710100846570506551557705569956709887386588039482756517649696294561378694210287637104867068116806777383604374711428149074384357594069233490504351945819662043774362685391291150447532361614440351557696853879559758329204409446295226557275579110737310793400001756939088562722203413115408664989054254824145615517297092393216943932725140770328046430130803296835299711340081363783663822264430874557974128671487194553950902210754993617428858089763683445518837337573809235769419940501528830816353999748485450731073604670185375286514351757214940793778273)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [2337429079995895643990282630967,2337429079995625428012640401210,19148219023323572922258610564528105,19148219023326967411398549273737205,19148219023323572345778062756706294,1897351106025684612072403930943498763814580211058411747551424279831929832396879871]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 233021740053185556291784709181946108478948848667285369033377476440946177255402049562812075493627417907210220201139171971370759854174416900106730185111574483541253137515713019012396531292788326019828113929666965713118177215042089214866734939193489657264827268432013722486268241037240845673158542159187965436124186029930633974217098688005150136761346756243200543754388998786609949752359009986749489384236809551551024086339883595568145046615905808452726800374886564568057469539878976046039382275690478986772904360481074866335266360800937159424110893277715260327803856477478126801784833616433498250204297665968522384756642305509238138460947759218114947269029058516732288658553556094339419880598201827981037539273411138260228566564825772215362628357765340188993243128824170303412390347773410333467328868829883468181094923888271733311107082733640247619898804398312129832961305894945720600023963499251927363547823957571325117666246740453244082068025245802802371322465471786786286443413567610083157102114276153157967452082887082940296189098862623343265242581807595565929575033879542735527229162198033147111460670417841223424124456986782884817266538893942023557713342338007360049673028249885803614858991021239594395913748740791686202255874218891079935872918021827508955668292289980931470932289583672810999730975972429631547288879602290827764907196176420910486931774013669109266277735088245861351742372929218714065298046037504442141082901749356009547058096287282380060007135901997078520004423351998293044037950420101327782036599667899768681782225867192835968567396972713579162731934643202100368021826092217140373601255955262366220596285126103595610568472914913653256914979385888375882054281242076676782031551917053225420451239951346134045457535981286261679733614413675754990273000858508490438918685214505263412317929411818629048707932792328386312642135864746707945198360462447700717099995062575802808595512519839595085870515212851378750627708529587035213873142134546129368051597050720710177631853646455110296277634186816703985011355482637359951649906139378025173421689015221660033316891977735179500246992778622415994868161483331004384582308306398487777168056089274580296100135332106969677379526543825456271371673425400508528476949295561766442206675371817968549186674412503515549816952962273004678780309325346423696351603736686475606548927733818536075817549170539018509203793568643184585774642709888698438231389132818812546687818726646445860125217707349503013426969642640623340034976250850572994131829929866590223122990211685555544102691791521035794147192030449629665052942191941422213033643722277856974754873218236298757653621349914414486753531731890068796097568963157194438035917548908720003186575644754872487998304225872715358557673020303779445754704898200152146712881822456662759195727574098435077560277)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [285330698241644683236112503]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 120 s52 30720 (Replay.Compact.unpack 120 30720 182060555281995839545995323178272732451471604590251484832810532692773558604139893450593114495590219738463210575059839853551100869205009045231121196095712231376840741392340055822988695364719119316564244050451341366960744885771234085678440170369098643089007379752984099817049626551547258803330146377057459548954587307668540289885784466461768488857526766430282827553236461292751773394137874813348199982908663564619371545617648144074276999177281466898764738748424606047133431806332484728844711949402102412552769356218789715614581180487815886997298063541143664780364492888192211084357795771880840873829297422998655924856595323151272783151415300179808908784796664821200389661)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert033455.Roots f) : Sat f 110427941548649020598979478536253548038891478342393086594483036553740288 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30839
  rw [show get s53 30839 = 110427941548649020598979478536253548038891478342393086594483036553740288 by decide +kernel] at h
  exact h
end Packed033455
open Q7.Orbit033455
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have bit3 : assign z 118 = false := by
    have eq : assign z 118 = true ↔ Seen z 53 1 := cell (x:=53) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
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
  have choices : ∀ i : Nat, (110427941548649020598979478536253548038891478342393086594483036553740288 : Nat).testBit i → i=28 ∨ i=44 ∨ i=101 ∨ i=149 ∨ i=164 ∨ i=236 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (110427941548649020598979478536253548038891478342393086594483036553740288 : Nat) < 2^k := lt_of_lt_of_le (show (110427941548649020598979478536253548038891478342393086594483036553740288 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (110427941548649020598979478536253548038891478342393086594483036553740288 : Nat).testBit i.val → i.val=28 ∨ i.val=44 ∨ i.val=101 ∨ i.val=149 ∨ i.val=164 ∨ i.val=236 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
