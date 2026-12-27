import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,39464374276,43759341573,52349276166,43759800327,52349734920,28589718409226,46181904453643,81366276542476,151735020720141,81367350284302,151736094461967,151738241945616,151742536912913,362875617185810,362876690927636,433251877556245,42685992983,72572331266073,178125447532570,72572331135003,107756703223836,178125447401501,107760998453278,178129742630943,178134037598240,318896225947681,354081671909410,389266043998243,459634788175908,354081671778341,389266043867174,459634788044839,389270339096616,459639083274281,459643378241578,50583172649003,59379265671212,59379802542125,340889143185454,393665701318703,393666775060528,72576089821233,72576089690162,138547324489779,208916068667444,68176969437237,138546787487798,208915531665463,138546787356728,208915531534393,208924121731130,354085430464571,354085430333500,420056665133117,490425409310782,349686310080575,420056128131136,490424872308801,420056128000066,490424872177731,490433462374468,217713235562565,94568470122566,217713772433479,217714846175304,367281180872777,376077273894986,499222576205899,376077810765900,393669996810317,499223113076814,393671070552143,499224186818640,156149175390289,217721826545746,217722363416659,217723437158484,437658516033621,446454609055830,446455145926743,464047331971160,499231704059993,34094813274,34094682203,64700649565,64700518494,68458745952,68458614881,248518890000483,248518888951908,283704336617573,565213677391974,565213677260903,565213676474472,565213675425897,31947657322,33021399147,31409672300,31408623725,33021464686,31946543215,31945494640,33020285041,33019236466,26576785523,22281818228,3664450022650534889795930886261,66311590006,67385331831,65773604985,65772556410,67385397371,66311000188,66310475901,66309427326,67384742015,67384217728,67383169153,60941766786,60940718211,56645750916,302267762492004626020765829,274910391472262,266113223659655,266113222611080,274909316681865,274909315633290,257308539654283,556419732115596,547622564827277,547622564302990,547622563254415,556418657849488,538822175264913,538817880297618,279308438048915,266113761120404,266113760596117,266113759547542,261711419117719,261711418069144,261707123101849,560817778692250,547623101763739,547623101239452,547623100190877,560817240772766,560817239724191,543220759761056,543220758712481,543216463745186,279309511921827,274910928015524,274910927491237,274910926442662,270508584964263,270504289996968,560818852565161,556420268658858,556420268134571,560818314645676,560818313597101,552017926656174,552017925607599,552013630640304,283708093337777,279301456892082,565217435947187,565217435816116,565217435029685,565217433981110,560818314776759,560818313728184,560817241034937,560817239986362,560810797535419,2436534410725430145571917435068,3723878398533872686337485443262,212697006996089609019136858876800635077,4864100920265314507,3723878398533530390769667051725,2466273990019768437023133438159,2466273990019768175309298045140,137394981971901297703154017400068327541227433693404,34831632655246777520350,20852545625784340100362611724095719,37931045989389130797289,36455018197933184127211,37045314008291889778925,37931045989392083587311,3169281252668872081673844396273,114634428658,3377255188124370147898277368052,114634297589,75976118519,112483799288,82955899129,112484323578,3060318349957280364976253833468,111413072125,17525982839803295234776373718946055,113023684872,101210689801,112486027530,113021456651,4169522296563682141103287046412,101210296589,3060334074553449714211733901582,309521760131528172886528271,251482546378121308857995536,2466248599036051936418873250066,2535534550739270582694312939796,110874038549,3060330439510768553629420556567,113020539160,116241764633,3050424504443971346348949246234,309521760131528172617109788,658865096222756303902982649870322852565277,38075268793209763008799,3495149591802810657,319162319768746440194658594,319167042423477280056840484,29517817253581004345637,29517817271173190390054,324003335781555780356018471,25385530408289024741672,30108185121534821667113,593744332591405,42417525041,336089347386791491111817522,336094069753274360757031219,336094070185633119124132148,26861305980577678692661,31584104809011551473974,31584104822205691007287,340925640961069163683057976,340930363327552033328271673,340930363831959589640278330,27451601799733551108411,32174472685761461817660,43388579617984232886590,43388579648770558464320,3278990009466687810,4143681137921823044,4143711924516000070,4143711924247400776,3351056400671379786,4215747529126515020,4215778315720823118,4215778315452092752,35421207775309452284241,35420937548335619248466,120960507810131,129756600832340,116561923903829,116561923379542,129757137703255,120959970414936,120959969890649,129756063437146,129756062912859,402469848453468,411265941475677,398071264547166,398071264022879,411266478346592,402469311058273,402469310533986,411265404080483,411265403556196,384457006108538435426783589,384457006108538434353041766,384457006090513040727282023,28337640056400368308584,37487243142355005411689,37487243142353931669866,37487225116960305910123,48110946171231213261165,48110946202017538838895,3855521139105272177,4143751515256983923,4143782301851160949,4143782301582561655,48701314047981123604857,4215817906461675899,4215848692787253629,406215605132538870822867326,406215605402765844655116671,406215605402765843581374848,35421784306439089033601,35421784306438015291778,191337842971011,200133935993220,186939259064709,186939257491846,200134472864135,481643276636552,481643813507465,472846646219146,472846644646283,481642739241356,481642737668493,423142632912737698654917006,423142632912737697581175183,423142632894712303955415440,37487819673483569205649,37487801648089943445906,226525971583379,235322064605588,508035851194773,516831944216982,503637266764183,503637265715608,230925093933465,230925093015962,230925091967387,226525972763036,226525971714461,226518455521694,543221297156511,512434433659296,512434432610721,508035313406370,508035312357795,543220758188452,508027796165029,239722260697510,239722259911079,235322065916328,235322064867753,235315622416810,521231600554411,521231599505836,516831406559661,516831405511086,552017925083567,516824963060144,54014336708352823988658,4576185049811194292,2228558066273847025726026191286,393640733708728,111947715001,115168154042,494823455625660,115169989053,3733767406867821438183016108479,101211345344,696978715322273208261364538733333513376193,87048562510824029707964874,4576185048468918732,261159709220025824889737677,309521760131556759919956432,110875218385,79794122149425116526809557,111409926614,59622146906760527679959,4197858474402779608,272035318491314928902377950,112486945247,72754827745,309521759789261203912298984,102285087209,3377251560904081342258481074666,696981374102783336587683127520878750470635,112546732765794999267990890247228492087482429084154,1393925525683627476761882463633337637442047]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 79000512790487584656782988679786218170340142841163129282385055116261223960140981063655211158648579082773114037169982827067363373951906839265040907531536154110686300713973370871666855606666237889921729299287018084599704157605393432080276741913468362733582125896031331951867368369703302594538758742542023202183585739025916811735869381325461946427498546779206856062615336008621140918955937637901148297102676831332062534537816252978237756606959281304915063792256525648528160238664587342259259933087174008693668425023028194446962724881646670081957600383509770702310949146934492276174900153964477538828172365107476610682323753071214730614114341733874934016689269793414931956976182477730526243181988737184852410658799205230606001066228170228625655631567056512154325688343273199069510303522117980307277476883970753878729876435754337476621083549073902155043799292062817659457058138761753460815594854888017623482146814371069784860887326818492031909184265241977622737858589824006863768575646811368434610124378698599860641001237148012011735145577710961159640471630626095089913384796473632001891552107739730711814038941782370996176467291165758648114185976809294352184710747797483168605100819497422300818335940814782980194654103506854030109820243496148697950873709694014158622130515927949159839154899900212863500139418665907903629180178583959258730735063793604769949708962179363053157019958213633807110981594371384014729767183490433322238695351908538571846193887942825802368750449659208416687949121378371642012839444782967041959448747872632732471552476696142810520621020000947800620675212470337767557424763007317020071022892483139911177659090395935843369092182405933068812517908999818782311113082635485024286215057185245615807947437911597053597374578005858832024932049766243247408412807181413721765634294851028972431637076262317061972485642166158808208084365474703243237030135197817399127274138453454673460977388978185549252425426165067523937802478723969713607328452775456965357047877629429017533252519986477775915704882372406131004594279697564312195805038336171963002314160294550863853025620448193329817701048606087733933214285867405337337669597397745356802483500242103513694705593250692737251410817943669913170095254763946652970670877445396181844632865081389720214720265510432532622951624859096153039996842860120659808570440608340321179859467074624705896435591383296180141386518480405241811159402141080242810526288876269888129877012415886776657365353256753950553661191958542264172523169376819345530949381659688734227981928399817884315990423116538829993663668721261181087850394195889130580561763075644650587138778249963807410177762713302665335338314869030357308962839388835091544243355247453074819293028910623719797751207034588488258442418048570323374968160270327549750479544762987064197680170801721537583118288236946589680878990331461755586613758487840504127983757128551924825278195613276907838251754721527659727110782242919360336021400776054836799598775522162630562988271329096176115477823925204720275112157132880706385323643461763340788095733311636512746854171220394232353397313377146459721473160473977314179015814178566139882584573807279574539991194136834531468470004536864725497381894416594672835898086219592042203228579251166262805119124419863004165762256946275176473720967659441273874002841509327596414301171483846459424863910808839004226894944859077843548566344383421873428995658870318284494959553678619055198066584540080053854888589400337309087969718321559438732374306377410641586163238053829013749844691765349666374232978052288513859192351588382813627596779053269693846925692453152287262089924593265743528433784820035723359691286986178833988318124052771956480360135066617563551082784998249671327218412384784362532222519501286543438672731144263276993184626910386891667105435427130460488313953307930067095030977911747135264225118858314586592945898439250956640341172786950799777235774737122225684257997116380858287350075575102765908088136949840144572889132559125560586214123001111531289544406475493638648905793392647649221829269062129648863482199221939248918693544230110796460178786510866094310778017800112279688695859945848877583750254991291965001055457902117432894879495629626742510947689317415305574498646235746265179547642489705192768157948651731900951142428140353915722637952986753766785026)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535598631629958419789272519202,128950532044904612465469050751841079844,494832045822502,259947093583189105867461160,3733733552221550857218265715254,111950074423,102286266936,3733781919438559667069225144889,696981374102832885625458049498727904449082,2535591376451691220324127314493,91545702974,3377206820907361338047317938751,57555030535047049515584,301050571432061097470530114,85639795268,37488270057640664666694,110875087431,3377243094290768918002879107657,170161792854875140864925999330224968268,37930991904412966883921,24989077512599129104329370668143187,24989592563355908034772119896625748,2436492093598800619555543585366,102284104280,3763492480381300654498920665689,276875449492844469414924890,107114893915,18256347681333354156123599628341854,170161792617182190251027816192626594399,4149726145418158633795534590560,4090301387899555467252321817186,2535602259293131170995455693411,2466273990020200852962547634788,111410909797,84567364198,3119751561396466806824578519655,696981374102832885625458265680306111255145,2139420335421424096917827752555,13738484141901940998722606014520339501941690988,3044780834851951213,2139420334093006322031607288432,261154986114869045418922612,3773388746107648353987053818487,208698694055417311694596511597906006649,13738484141901940998722606014520339501941691002,25151356602514042871755059865260667,261159709220025824889836156,4053699314454565501,2515789173149879217919099015806,36159041524856930374272,111411499649,631633200001292682669240756984256817009284,2515789173149879211313169830533,114632069766,91546620551,3060328026086924428792954491528,85080409565397538043753073525094224522,10385792168768809210337252948447886,4053730104536011407,3050424501787622185336264331921,2535573241236033247208534971028,116242682517,37487999839462923473559,297428516826132819005346456,3377240670830688905012785582745,631622565933907760608991022519300987163290,91545834139,2337513715282784948292176712350,27585225979347966233626715557073567,4219039902858040366098534765216,4161763684406006434,205376111140952778430257856206034571946,2515789173149879217919097967275,2505892907718823560785137898156,494823455756974,85080409565397537748298897181458961072,20284638161718386992835151904281266,309518217924318261964444339,1181593977776751288067410575130000408056508,111411237565,86177911486,2139393735511185351965554250432,9817646994826985257848702226797251,111412286189,110874170111,84567298816,3945498561837077253,3367337155239384912206964069135,225986366405764229705332955486259647251,309517775202462680950510383,18256367485953916500659467195421491,3377211657200935615718815568692,64474616915991933141948237692260455224,17525992734859062564842389647299392,3060299007143878265344639767365,1871944278869073275734001357707,3050424500459384547833505518476,1181593980373573177269115593732552158483353,479409889448858,3367460469805146348886271071131,4017560535131853727,142237213195982034311784818781398373286,124239058379833143089262862246428638305483884204983,73447549767742008195880723452924928544278623589311,41525489723387704187843066222683368183463588259334511260909281117995307968,528174730519450320312138233037765252355011,372358007887384040822150085,18256308046692092958116259174454215,85080409585215458709241513236511724492,80427868003064573115442602205338276813,601693290163862753633195063805531631579426484224562136,40378953182314550987760639180180643368355965875090482910335989,4929071433388006712329923610738686255332975979051132261375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 120356660834821580506578389180376592843977147597622731403500452135670040898037220923045131493141005388719190350824585237744548711356976736433934854190787896558596104705726425022374460616545380785191209327209870313631440764946548529811876771100304649840788101683719370092975420960478527250195193427268435860381746987642346632404392220964543270846871216713528886247433311413912847872549936817352034862533860892243951618233678263455901442239678434320928777135103095332490942478664205970972458635712033529382561957884164092882047566494167825369020964436699592997396352140511816295303286166025415190953668159871508547317339744184664963667213592253839961225607826464942246103777212681474964554828778253148999288128820260986582763206777811780826757567742557619717959827572948933325823792457915982131520764861789924469535298807038922269056252834994171990592241696209309411467679086314247696485906732496860170816123850231254398707704284552028389903239370085611916735659272460797568297550847753811265847640039462477336716667362970307880602879313945819560677635167528467830516217557250443543002184995108708566435110870638454477776321213317213223008349061401062341836438761324265951490769085389924769174849675851230446569576072137589230892467826443509966228707862644283004048119937535817200456731849641134337048185269511479711994140070365026670193099842996383195448754484729783857067776528289295944767091920761539617413850144828689156703957855220997756348815373063498441885812582909243465767081603268329710619417095964509530139476138942851232485800780850427544133731762763572184152092832043653814858544557355900519798765872533042902335061429697477178228104382772199284157603553054651684466956190474799885671231500649008404479658306077012968556862850491534453587987695880429242783977287189099280098262494624079714146756836079817657987720400149596233192837092544066875587396981604614174199566348001178514372785911575290341221327633447818365733917690752494103236995601645886860252123172840561763106025561441409264534385886681023371005276084550302785389233428663803342525259477509249090870323307438110133912733667033528079271273820509834055193370161801458492245131649551069775954245807318931186868203308630073297523137612569572957785462293509945508085112767925402147984554567153604461236759647879056433223107959840559036613522481303431819613582578313808623255535218845858073111425321999030208161043496045393885180568111846848169053686829497803057673512763630495453862068500071940754457790259281719632785854209744840987423421117358207332965257447074433703690743414590796014373466353375951545372755814187686891798258143184498495371689441788598991814219800997456486977290072382826978063757180480076785842053037240294325130899780725893475308972061093394972995386573036395305760493636786848064547975996606586663069327597763884423963033820611786015650033530995336956958188852083054827123002664796654051196620118161173763231496129237142744265156649171138630911793880529009426299893256082621266158900049229656883026455477033265889645285054494401265438845998343993396026011066550335025302478350209806619536736845459943681666042210943446468326119705560)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [116242748493,528174730925098512385171641516710278075470,27748564899480122982871284213552331,2265004514635331771659915915425040486929619,10201415859687953944376747136013281606034132127980070409431,48111000214426741707992,3060342538067312797528396535096,1267796893092868020350610969913,28559791844126886901709087131571515,115170055484,101211411858,3733769825604958437173826885011,64474616915991932552066811280126252497,8965928689372919386261253494706581527440037364,1731562723456584697078994972912877554046455,305890997743625403919832568,5296870362830400027554680305546278666631926382185790445053,11106778446368148416517956487212231888940439039]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 719928356926103084626103364823503940124371699621187047900878193289111310664637222580736798353028436087241564403401282755236645815709032639371436863338202999993063542237117290325619589405050636886305034414850407151341096173197874628271189197623941454953674679506149204793270984736553121517728141894234971235770067462694713992494286058630463653986236385056295789477112493683845693418144713911591798045679657369208451976450245766320067335562092877541328426440153977113188244697840377200858255023989590955761713482728480341627737081903364376047686901812590639488853224422985807642903221755146826691587549533090800328240452644105296238575476271696175601891787856781074962594257577376126070516389459110539549408965259505464562560632563967572351561756120632130220788251696806050576274102563130312565878103806142930573143703868758230742714810435347917482707535415525722031259398555336269280274087055170709056743926487351240700312346623506136366580273234847638323476201056358994124165705910921684640087288187870676224836568793256287255783318202987388606151506298911494914259486729887575134836038620007333528084346762301514125840044637299057576506625982845177857111075292351811434074380601913345279378047994694585527745810732928131784829849998006828553410246394743766106401036302335393532141760826592786465040100369085033933534359261673875821203236375583630232638728875008917369096209423726717102574225469428883954766493381264170442821269963630229078698912625094813626622793852452782377931004900986696250863864406704775102913171124216072081023451933311746936389099088854633236640187651192556958375946153994075382781631710889172185521847403122628401878625367846136260272699177945124471548028376161015294330604553982859210845752840247374739263858223805584547419986355807370826593168747676605789582120493162708512927862281018978652208808635584468415101450515984492913513438900918140066082666617759766141728102360260117782678840017541300806700727106177153498187812935294797236182914312640545441932810024468956159064242897403292792747818989740444992041080750412460752326874039733876167268458955269776840883098945162261158766046630162610791844276955779695464763685515544541567552874594637898974705791080838432941661051456183982660380546416991169093913805772902836326666163058384727077616332537313986256553440684637133341155048067949001274818032854305243080901406545008518764701329819717699780248732935527674283008292840666940794683480732500069494882707953292953082427269728888863906681576432577947884738309864430877886921373548591514247383332096094318907922924726557444131780284121435489287606517667977536571662939035385615462568454051991019123725224799450588529463478078465721761218574642079426153146463025434273086343617544820820101289657507977430923359476358133733251480182454579885447722427454044977952284907081410691112)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2060180081139792081243101992451,3033349470823141130780731363315763081855172476026427206771718050420247,261158676040228097951569432,123321060204446070283441739,8519572789864980127609081756653133,680629208458792918860629032864177065432675,165508683246398600224103450845266482793,3387244541138215607317457213034,77586732737,116061749163933394472015555,195422122309592284486316439263482253941175369260671689152291877789990067377883,116066324010511268015773412,8965928685384829522887526432931354911495591694,2069142770024421090913625308029947656935184,252580904514252299758393895815964399380,102284039957,37929965000122960910102,2139382853407813291839349593879,301054261105141609619658525,83086567383549648681295303699893720870,696978715159736629234064565714914112050984,2139420335421424096917827360563,27585275527174011304745961651836725,85080409377227022490488878101558859636,73448887790672523451623376814049017221761575589843,27586305620232762796309869310384085,370281716786195441499257329422106788721606391143387978427284461537,20203419315448884040059363171899363,18256308063624138000530141489305574,61149761787264295569414107316995102696,124237675684624855792586653348144143880239293536238,3050435382119944667201675073519,3377251552491285059775043868658,409775835177861430773512707571528698311473442109992743906723895289,3367308141019678094922330281978,124237675684624855792586653346815545961367978252286,149555675657200476019029149341778352127]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 19245404102544002558300537303956980871335256415002662900571243199822313698152242473781920601767138599924702461574104640236325225181906588952247442874867996231268173966612565063012067732480767169438234116323778950624191509278146805616742353630431927501383879827880623226927078856850841206827127901380803473638827392295246987092720662260884915223925193644309590366749911684850874840834361720624893101814809502770503860812469887966558721788935968994795785382170230244576641660962571964283502714936253439970919053402689119936639004768887407307603427481751345818632634558899603817090402768265349926523245917028838192954973936819957402991361145857006561482897203601583851987660991095349318846771372098874470570544070726509466074506463247777868883536872387544233354647112199693283917331294516062832586389631577429473302550418780077324976809532796172241785537239294540200440517258736571396089421981072085438530162729451003516217227035524536110887017683618299031829545308744734070356634671272135432340750974063405908695727681262828193750839064529922328531467063230385790518111930766455519586687310191715652628384303125381254940402406472887322573045721342906103889445663030734943022228519220844121109879808642897121263214034309975603905192852118020482992986962449532738576717101286779091275853089479795752186712044698611117886009806084675494148939157153064206438698375687071045862658226488003693065229267762198214608408347750080981319291916488684346479274617231835567527767143319874381709478583683677316650668161953076396739194431673717035321742892700442759621906349301589625434475518054944142065339498183020631478733927191381188014510383427921748689629566835605582957612089302649243878921407616499625280753695027864067037788757657046757689157541495084801616667942343102801983758326454474942445348915099256956529543633291312530522569424123142258109353982912773848896223025837830469113036233550183358506768189337650973894695260494196361588795476039284059825485312693209087881627033623670040028040450686818857438919934916547351443988896978385710924133206189122506835482402168974640716395425843732828003243219340880955294252024529089688908064828398586529813557059910796747360370090254003589439960892296529420454498191923259306222356209460129527675484530450699626239851723026506491246140931195113900265133597614930852989353674425970175731884262443868663770293201082196857256731773876026253046069418775272302476513597239139115963432731597076251848800698964775062786541508354625266484133028283847883637882984962114106434695678342621888722259736361615333438233150124105733025017081840407086860590389837754976176401801877446469898705948320829297537930703223794049019652220546674843177929241388325648216932919309068810072297943369416511815963182067916533820185312922778168895809949147586457678047177044278284334074968960161733058297453238053540492004220322456770494226952060983590684389871795818137441337566828377430005)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [85080734083956032764054125557593020434,3773383902139147591971316111379,1546306885697102685923231683514585120643094,8965928685384829522903242468586345090766772549,301046291355035431272225102,3377255183991795019451439520103,301058836167894457858005354,78433863720403438731598630887294114180,3050424501049752415786249099653,2129499885275185556081529362824,424454711449994,2466273988249313421886431697291,3763492480381300654496773183884,9545813418687584344899907445408878132218468849,261155133400564866099452403,164841797608706456967144425896317590009,301054261105080022739851770,8239079192506607676428690358772683685908302980758098024959]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 127732313285733274572957279749719970531392179670146105524464458418680711320278464359150131905481845267296009388123275113915958155409291999034886549478010176299572554850443915693309399431628443088850431036988305701660588065827915677370597596319825603711901034600397172869731679946581053816060319305715365665956620550274108345666981272493159946680657128017205941830901329689967586024661389291961752389678572779231824391891156854135503570041835170744846333220234414795896712162677456418821841598670201365052551776604160039522364786520673393861227521407475273974389656585284251198028347686409649472973939867559686736369633882228590887276811814686837049368234657331282751552605172606499922181961322559142855577016079505913586986703389975696684305792081620394290624596590316745101717713080715332957114213071253742145915031896008659602804783453828861208459385679878196430759253787971231965163604463135965882082228343362467990980635037689106419457022647942078121521921546631630366518742754738408674929863771913719517821618577550995310921585060155141163759480196721502471682702114029321959919514279671616544511136869247643145332655929425415410879603665520766508190303942951945142119297254792920833911741468042817810386048819036875019148615012538989802816042751771118911573673281571412098404025022128814907023250363826841818413091951247951632087741001940713156716713110147333001307023588329481716284201434633203287954331529365149825817679623860922001712502176668451647039846303343985698553303462425752836361036352144924799564318077174235730489236484262002502913103492063308639896908930294371895579149279956235174756999202620350248979869693445796257314341732885496142670361052549953665333237667829891095603986877956691119603157204159216073752549577134099205021577967903438330174204162431883249645206627458949511899012271408790956649031056311893070577030873220772202474680666843229260048270628500558885775293218135905823582687848404390810147097719667672216788485591515008380398312910229070432264926673103197854191469772595806990257395171093615060195189937918132795824399303464101585681324094569130994696485004604002173784357784467241811572574588586475370988315049128343331577407018809876833672281899407331409133960986721041645615192311508518089312201264629066288920100876010598364985071996682716425966874877126334848902317708500285394533022568745246373922383783839345177613317381553739907028928913115206070516043427859485426212187621476690419785566429923933517068157864292570845726282100646643062212310249298303629754086905693928791275092523010281654131986245140349440615401487775800718143238732636948058167390074366187406763652528899328043395642903373853942308257031120378394312216609288222089337877746203176090310950081715985676111733053468371596841856738514100903839671239784720470222071736554256522944661994811963007645277634667408783049316)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1094473716477640322620024715379407658850884,354084893530694,4110115687248704104596461591135,5575817922198751982131930043616750952757467761,287376532375406765173576178054016038670180773959965308,3477198974897429117,125619916038309802911025949317787949739,3405119383647623852,27894737990840475032237,2416681425749963741712016874160,2179022322549951296406802700977,110338153188,25152099518877025883517150947384040,3763492480381300654490599135977,696981374021673534228515032465763779484461,3060342537476944929570284116844,2466273990020038653000773933945,27585315118283906760632952316107643,10385792149421420763507960182348669,115706862462,301054260744827251150953348,125621863248666956614217070245841345417,301058836402152021991660447,2228558066716586913299881270176,272040041074076150959578019,3733769819996553682239638674341,1029115575519020005883722981703765362646014,2792943862508487259193260710911]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 490688237772431826273540264719197316175878868644965738817553736858944892259321468819854377508355975036377400295730211148674931672129202664206349824861837198684814374052567677540597279367598945586319238354578649755362249149084003882540381109652116397498336372108828650151505556872053522916171240611191133015305371530612257485884792808978196067481888858245049171966119766131593222888803797791714713486103238731892079195400434302364761113773689268911312762914487094375528833441924938662724656828832619864254573752906235067240897900066128241949157462226383709561405890282054467410641495932301237166734160730916223784335508712397376106086142486169752438001205198278855811086089064018952476279661927793974852511588431810246576344781516274078948985952962278790525584234292062851988019733320192217946419505134470320796890171237614183642632629055001219175577192533180073607969261659492324061148171276823600314475027098207767656499197274487634509534871404842713457780675344147367692770725674124708655751014620813591774341678356994521504139604868431762011757829915302184985667391060670136362335224149733044073411685153642763976187147199783267988484719693523018158982202729259800402082462546318289633114065384440773872502184967074548557637853363214956727244113953659234212531178728492211912943938358477430516404335960279994649875304859211985704342163772250869385020149179447877300102899530884997160000338566842188617203821803789313608026390069299451647763172675988160672253878671989884115325410162778026869753016483703510984502466646284359419711057206655104960673427101428438474851965930579711700816680860352327838116929600405206542039501695009981905163837743775304229167878233872785707274794763591169002419210949385749985244657082797798131283929214023313478145827265689848268577698040495739930928619301116283791418255238614666305216126058420938642684261607651824567011062185513911827494587813090692922144884822772490217407206160967659875030076121115789145686650824305997196627966361604632616287400681761174042051635995775873018792692992152784806009766915263600676958031011233698632213955969328302712326911770090371550902949169839564548609172419879700260838328855485414110734891786968453780622845991353385087177122873207185268081558673068543762916609853251887020869851469183465150663367345228292711951100457945984357361535753055090957158599414111288519992098694832584006414683219656718422835363289201764857053755163088311055181032011524316871683226147640745812995247993246198656313759488222162281171857132742213659022204390518465599242159317078237852120882570632398534371700855500078830486746741751629601709831220765948195795490492520714826701801832725420602597470083688418261344878685283395509989481407439735321001551930238217267909858408398653589550822617414489157666744358214861653377586129516030950200127097101373588321299693264855642790115794058877769708344308227213104223855437489878462371316)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [106578025472,65286421910163812321336323,1862103543383396468003066148295125013896198,30830530399284500837729461193284616,77376122936265260881419274,15701123943942957773698924123586785998763727887,20852822958205572092279779831618610,696981374102832885625458265680313627581545,420053980290276,16950243347468194056277169904536268709170912557,125624459902224121811977878841090809212,454573966370951908428520829,20121111073482033833213905880096126,1007348135993698094045432646920299457682825,67601989059053925473968234274017361695371667447204,125619104722098062705605869869655006635,56448627861063183613140328769412974499633858501379683259129273,2466248596231570321483916156349,109798989246,899408565116351,807049588383168,2466248596231732453269524749764,2709792260396625796443998320601349360757742516708888574786234860838392,1245302442959023877665093177813711209691948654395071999]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1354958386722010224843011089239500147525023950859694863973387086588936140140365787495590161423206271988234299932628769408498539444698935179878211205871797829980968943939416491838399387294932052233649202493683511803246133948046207222531153418859204261183614069112331928310558125149910020432950107553459643820076163612640247753262186418426781217390608331856597835257733237210277448626869899602663388727086945461769978427577503498512495707636250305939461700541839939791909301648059518704318805212189813462855925981621029793746959477385074206572111240101115866029230295159415457925364976351472864890962974391609851690811248901852503256974441186844753210251785489461259105894803560300203391017467421631419589130770295486388959969607764868462133920686542803832545019422206571606487686028547198114669315779613577125328168114009019532853750074368164440757623362479568330019267592792153558674231004438817425317207811424422541161856693402401785683559364616354862614926470216354425360736521004658221502403344369178470099671215218607286623421867533408416517054076779639564068535231683227817970913594711413780848198931445603838027943099094213241010805689188795586645287323752694619863139255342447083662330173104845682074084177688867394464660079693715920458341581632607269454040676027209770205898842123856494378053710343135119569563432061720495445092356166420296997942018282615383364143629354118189175715747071120965155083849003005966847782007560570390865256738869319924499701463058442184330582371055379642171292775599179191851141529455773987521858173372848321191887259463429579159643150841336611585510646893544588724557871793448056929538340114256710682239615572153658882992755702755154611035931238831553051234587674929397061428942853696725049679043559044947814510680804510137375261910931788864265280518698835240349507108636941586883202114451115352769276051165848924529374519279490022104099476666323098514151013294082125590670875782026529033043836583935713392384395593587657792709262380071029997471987528032246939742297947659226760170336881401736001534060419858625225271176142460446865787952221799152248086952487473656598324144057813330592700850020588715605501614320440200008489047346386441918131060586207937004423941246342340169004151040419536937877204466735432826677191994212674286153886684363024994638326262090263516120003240131344593965597709073108402825465365178109008963079976393049952904462690482479953830276319939702692214812892177703779739836622685103767332842075512924796674948764546517784769797041785129634053270936900259593327755347578043826589837852302636703515701852328163268179862933795994574983054138948635330782831137301893769588939076010855942009308564900473701339739744422538374752147046154494176697478555088554842663176819415737598282458720045715984843108196876370048930901403937663187779922655109286191596947646604776734)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [409051884002975,24989741192332542303904582723051197,3109856503562993133419739553470,379621155220089734597254848,3477194569871597249,106578550619,4110067324164306460788136746845,152341183463883870201978718,3387146615047827863366995222368,424454711582562,4269790724654964579,142242730516518496063816515498780303204,2337496788550188712019966336869,1007356780438434680043040468700079680266096,205376111180566860277685835362585943926,1856706216352073728564813185289429717753759,1029098958302813697823448460745618787803042,61151628056168058066802814175645671332,43191389010893386732355706504195072468402247860198147384188906,379075716778585815915409430807965125896036216750474968602730155600832847192063]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3298960223424867190097188457870927779076231685098137839820383327350312405312897855310000814518192980869522825129339481868805153252641082409666020663933310839226567762858844683579330940795390205822777321162594114228982000046499873574183191806851119423602890717619950729133032271620570480450864026770768618700375696452274051686945636886732774616541638124451240007847759867743508195505572855972386611822885734598903685764554800275848729157859109936998132104476808934561870581362430748633530360082888036105882984764829472967242844554511168946380185745244588381212845721862289742701180817993267551033408044242664982089510219441399721744437074549847038851230805736511760622557273118416784894243726832978729165044533926495600584748998967191216686812959157562490989202640709348492317133193118130941072508846396518300796334003457950153385005437328517851985623323120274129669082093486165177174915680262562516920051125876621045051056044256440278881838041805010531188861445995060906949309627200490933110181001347019510815167058787722848352350171230361494150175283376322420678134617106685516777065801993215501505819958320587399132775321303290468258894855095052439783467182411116642205059290932459535648130037208891545842412227621398766935771506704980643587249833684420797142649189548037464306152277352579870104377529226941857731070434797934977213391869137823645923365550034837796270588809219697520482932596032844324136282498545808626997119169782456766176661576530555243456964530909453792975988015582556698791472040192889438445645210063894355262412604197318042124592225555959200765524809136610588729443921600320143212883178496968604063612764932058160186546867701840110922862525225326720805725253758977891476860743816498945517407741846366995613667733875113517022666015351180182668934736793035246568624481052934875805097033471315099484536300141825167960116347470294375158233020721004008966873408351437606465542686275417495990613113743888338700304456974816606879021951402842032933072431983554668807048441462262498825775020616738291522500157317789139299669712877013594155454276571976652437890924970677620434118339965843610082013719949290013081401097873397970277424729817151514039858039348788412829160857193374409898157477515314106814655936787027294532215294836722280304137162354935094023993499767965218357902903503114348707325769113619262458088182420258258463863518071960097143538459371823653894513036928364777180030681928418281154178692879460350367228777156470433787307182555559596206129210688539300123830455898153370341099053655924471035816010837839286337182489007101730485147708074148576645605150933381380375578179193290611642211391759800278444614943963331300157185805263738971076268422655001920740317442380780645882378142629567549812472298092389654732336914176307324374577916567747018921437267516610149114889876082309743797)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3495195780149551151,23041778062448813420871201564532784,2505862680293238163808900161585,18256367490792277119308428443754559,301054261105148214207881314,2347414817892966678427534106751,23041728504950476403140589309534336,890612472094901,2228552019430148689280335782088,3723878398533872666537685197002,33798524838147258458315,27451655842929079558348,3405119358683128014,15334967532497663109160048783434022,3333066186584498471,20852822964251972185876998807232822,37488053876061383336248,2466275198946146596971813675324,3367348039704012264768180724055,73448887964897095315143858018038566037343650882003,1851306234759358400593474236483269607170522,3050424500311774540058531078619,372377044927268109079421404,4929071419867778369870630151104414750103399628868015006207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 605825710265911663230913114387161279843903354201417304523383500443281426188002808393471878374654317650932525630489114292606860032051334454132105747660520853710295707018322175383891976641095558181835232410516489056798840465987077406043272602847481496998708928321689576372170045977630014738483736268784185054534226069968518302847428017654661906489548671107883079722135311944817636721396745877649047119720551610548275513251668033170539318765869071790227344598715466315342588562132005133627414726992723762237478850066754756181021390343790987498830914237197227031354536186929754070506626906085294614948319112395804271096868924830680398584414384114666249636003182779427157505787095816722373273767021151084169319420478724903232181805085245034551196446466153988351458615605396183166944826896730869333878797641334828225809168675179293723655944265162844461316132866710118206980263955686162732826261037776769116861766901705653153859673001978414988504599640927691265684204260983572831851388790333082417210588708404774799045991326551209785966173544982515230358213910473480766744957657843926629785522368723735790633078904543414226834893170075505068454914276268562032804927890075600561770615394071211416212696549050415662880034177248316107670915948522837972790661955041238435811103169661667864421076283870412453373256983286958864960641670009256517484536515401496233467462031230017874183944123414065453821109316563525920110930405980834471895273498114663727606616183846186476289234585500824302613573129464694772829292217345584389209894524453157040157849182443472834224185319241962429152668873337602156469911545861558400420799443372923588538526036588692569210589524610153140560732226131221872186777378430145086349444593541055750811656398555823584385242804734915708624293943952412406183346791988599523978134430718135613595410049809730149223023446160950778263813577993396725496494376137388893067042178439628098945790524379586470380344263291608374106806059895939627303989364467518184097854688568130575538713848122326602389854414603693396756816317022971435197116240561027678517982702307872995191608601371851161234528490205906894990939688723895644397745274772076988086047866461109497590464947072724823913276788791631545720296682318077722845506097978612182894150285976585644834368108440867187659332179735082259525508767487893602751615002335675440980462849510189025498742394668785858558718843241990965711453046826254724751698464203506148024505131838741899943499360067092535254768704200166094092013971914412616239588806653733183511905230141299270532161894609848900112908005689982916713853840321602802937637648605096422847142903320643149396948145291691721946365316586341373133956286920561823417880746116918390075871048093990915212694044814174401149778614890749735767237035247218963119630134561775401815512365944895253879120715876993084911283342940765)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [37783417958417406108171,309521759861312199807738380,2466253434148836410800905921046,10036538714044224496466140976803830951192437283,631625224633317973171051494762553293808168,2545510613244387095289786311212,4060590835221856577763650642479,4090301396164705704361229623856,6106028008772518586718236825019315263042569844259893191253,301058984030176400136872534,4159609104842698049086676148838,124604121355442716404077644044694189434958868914860,3050435382119944667201675076327,1029098957978503118091621461675863706313469,1165260427086154155900525125221516654584789,340889143092182,93547211736436118167602139249131254553133378446298,3050504298417934283138130387931,82955772892,309521760131528175302452189,3060342538067312797524101571550,17525992698588926757256427866858466,116066324010511269089518564,3723874771756413842449961329637,170823161072898884941173652017254114279,372377044927268109079421928,2069121502376488509289034806377946588783593,3050512760898653571143843849195,1399406597324266314274629889045741146088430,37783417951811477480443,61873196212029320320721413007312812949511090370406461638616062,309521760131455601089848319]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 488929717203171154131081015849710240376684378034838504685182739373109468515378800525544843519392190463303481210814420363931497634209560285457939132530042310521948333480354609366232505205128129360085099452406808387190210056981207942314999525795460170982897799572386204025606023079606267652984575054558311785848921882945227636015233108695970674073770938740085441740556573537042855845604382489815787308300189395160501234184161731946981209005158491699524685731962687168651923264727675244738466195036645921652049566265606408862053424259779543533450826531199249377140546658061592913456277342030792776184898455717028311175937033704500441338069633377608259142514708042484215308793139938681094300614133086496039312514897549060980535755258352208805022981111494765609748977540361935908820407974823526373263890000872163610907847855181292633247293576527502206933964460963313560065597878433400600319792051501540701785628078143114798228504891622021753159264860467028392728405916960121149736355125211449076795064154608764605786213278739039250409550307431632825729295025364702124073205896412172578227918918786605343162518700015963170870805007966008858273658232156324405347291599216450373951635476989245742179128804410790792835171815695348995946194689121652938345243264010561487108394771481340615116465729696197936797979402902598455273986995274056673648983459896558191863648949791742768464249714369059725660857100438348874968494517291350403361570466438937395087999496901935517578615283195083139503759011590086243411871928652933429933061418250984934666073772238599917058589494917346453331828311002535396474592437009958943018618223206610010186843420683537201486176908848261766036212474217070122850021140155078052669322164756948857695240959514480243547324783301329585194128701195160092491468492392790774307900927199598755834132692850717336260220480199846000869559396762917743116427710189330239006935816444594461589091675009962546232998907191761756206987410664781328261672122924049098185138311817705505018252148693915037705517421225940354862732519381250764620948055914488817438072038250067786953706445650458132537937859033611064569326133568520096765091540874237006126044665187047648442391012070413066669948581123724865978214078930851004765704272441581034641306560620390327031122808669661595822090426061988065990766510813960868832391055068633590131229765353240853711788093722673490833614376983947435446490774544794198082474643356984605034664153610397446212406128320883594339381942914575369555584047943705322099139568656410766137927790421419346114955101156632719814760274283256194523366402093910259662837370120085628492798790700983436033412569731794345599147102223530093981800960487789017462837155808466396001520247385896794565647306900019916793857000168806427244224778283832725722139922944705358698470600121350087764984680222710733472724087471781801521977609053719925828685048873092479671502535657981)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [142242730833458955104344121034120799357,4110115690790947402684741461118,85080409585204575425241807997144540290,3387117599499919468162947163267,24015403015424706445376282373137540,28072063238211637343650178900239493,4119990192014934616617689293958,102285485191,3773395996563116707419160847496,24990394841607100896449918491305098,302264220284761710151935115,3773395996563116707419159274636,696981374102783342633197795423546388784269,696981373615817339214514435456319727084687,3477198975971042448,4110115690790947402689037477010,4558164052884726931,3763492480381300689674971227284,297423793991231607647446165,114095989910,85080409585204574687299987454724547735,3765460127175419032,85080734083956028188793187924586407067,115168027807,22717170371062191611217722778854561,309521760131556759915734178,490423798211747,295010370201160965587346596,26611551472499923282285594486776997,3060338910847023991884305278118,5575845164727580309013247775733011159441876148,2783029452564056233216267920567,696981374021673505213704561492348910576826,3496097431305398786334775846076,4125796476146295997,170825595358313044234894462391166313664,696978715322273208258412104823851318518979,459410703171527897864086725,1109322436390870646735111726279,92082578632,23042055367062242444125924841891017,102316221435188319323662689181951932165292365718736,3405066582124799186,4017692511425799379,138852245983103659876460979757321803717936783697119,3242690698760332512,3333066190876320993,1832372504112093116199152035044,33208012773636941128939,82219057275173043756439057489241426796119567639788,1170704944551013198269773395622618402039026,5615629435331530804268027973786971360364791113859861456125,5615629425464030660933261017935503893164157644981733598512,46003849347409253746769736307048728910490502085517451750712645,421295170548096084699273102204722330438895819042181788423932257791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 210725189154653904574562993883287226444076994224080639807972752985873304192418604375130266531912112146282120325626073502179787327889847381236104770210439876789450919245071904730854318580318684505433245357662286919015913318421832582512608623251377499185866093420725350010610929789512608850006847679336664340319484263156862773705666545630727403774916796264928401125066494260640278360801338031922731290262462829094064401732133169051556688790749846324706725669772546454125424048605708940518106881420110176333237886828065371300680893776962388550265769219960753340142690954647197423739441035964752652313181298461844362752344706517195443413446945401040069804108946826046134259149528424079091376308964271501442356579948107430882065913132501125479039174447463810957054397113498201047505064792600413937297313015641277971511302193702368931350370533169183835445830637223968113604093865092817817606398263620236905606540603463979313797535799861474667218965176197106034316466554660671295624562589439058245556973080946368771999206419344398809403414185488376248885688039307078231308695937802251526449170945128595834925907885649537315500620024914666964207336667478797084910732660738203906286820295027029136722372001259717389351348048138953803779511152278386314401575616485929471569176149620570052542195965319828127542935963635280180675041649431057680483136303788248517820249950297470248333068997297404486665781856568463655350931869450945414284543611155276357169886392550209829400783263865418676142256783737152043515455248618932559573986815239691900047202502931070511088100199434647903768008887124400239618112900335498080772735269542058176726949879290059549256293127230027428327668627467855886333977710725515656393118046185563603241932161900585056414887292018278135834668407586647145915221778967466979132604660278660482633780314023119163851628662875316487343473059446580099907641724653481800994105177390035994533475231609156496315531618685091531093427028418630106981063495729113892524273399831506042143848712417966022919837307069819274461475211948288673783199641725979432012305838262053343615888284619141217295214466885679175275804697930920457081424497516454171189498510767825441680238874832583671981381160537425926222227873419342539340329750762744401464493988433845350640872775867904396032308253752258857819695340775518020859385486970926281365748282459314688679224771181598946818624981542614546505316486761739880657669893282165509640029295192683965408880423461845521297073168914551991465118200463497785454738472884978894931484999293681114887303910376920139091608062808732375929604558127209702804214491484224990959425164729007083836680331949610366153464404494355246216237501397753464853398775877020575296917778799384100642562971078594740538670135083835675714693798713924780053238625088656583890246337789406120163671453211955892403051773900805310642049579277379892831034530219724790936259122188695356457857840285610535984331246705900338712504)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [766331449832169182141419137778978984528156997379073540,2228552016921553701824344237573,5983548095737220752137588580397634440198429584432358303256,28485177916406049383962,2738375504645760549,28485105885189549762088,2228535091960079097015898351146,3693299182267180587,93544535276734562776778871486391602790184337974952,2545510612801593179926718195372,82216470230837001786297248284343563964097735960237,4197862888555423504,769324605185553559022469884908772927039771708117133195,20852822958205128757853289394087821,37931063962007004817295,3050424501787640197535750563729,27586246187015568027596031718467477,297424236767143568129861528,696975387951878086046353748768245974443930,395840025372571,4558058480440289182,4558194842168141728,565760442901259305680752456983376879783880699997890466,25962752021863400093065536457975718,2169124849521133493968584681383,19797969277202149430029595651123116,112484984749,25962752021863400093065538874386350,25962752089563983933305315077924783,162180664002341997041261789205217191860,4089589554484488117,20284846164657877775225630957381558,4149705584528415006887483156407,3060294170850303987673142142904,479166094314860472079503194434721033103291,114094811068,3060299007143878265346250647485,499231972632511,3278961418137479105,499224455522243,4161763713665935300,23041778062448813420873401930229701,4100244807193104310525307267015,297428516934245611226212296,701496472119241,14020660530683201464268,521214419445710,309522645683402679970113487,112485378000,3333035376366004178,3333035373681584084,3333035375023728598,168831915732862106970707444338844280793,302264220284761723036837850,2476175090564401294441648302043,124972663165695978151328805160670423974511626725343,57997752392816078759904,3723869935315049428411557357537,20609364655448620215342686585694178,110337501155,86177982436,424454709585893,3621331758381475814,3367337155829752786761340823527,18466046142615464822723905212702643539415803900,2515789172559457227589882619903]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 137443206408588041935176086816437983058575718395892551098372825793632202709407593842073488069153411260408948053561743446558964457481870147669647400135583858087571248906381294608575324101769617706839285598747041212026482828585826073482286300409991446918114755217589391610904470786113088141699774304787507481647570542895369627186477692156150891424463570070231912177634778125102015183839032383625934153124095008276217548933739102534930300923209455241050654715713218232414353740360482580240453024219597123521376349181015843018655695059421116237341900820348053633736437646479771037084721786429500758227614763678755494376149892319234562166429026473825279638597217276100258578619704374041119428494891191015939201812009763286296861793014495665668415225699452356409343872503455044250705721167313379944042817959198600042923721585728421699826122082927604382218336531597815872156656173590466906231456414505552798153223953441868821014018874141044365914187653921375794064344611935019230978468345161528020242425987184252586564356648402193146107841233576970345582713280246586347380927071425849129024890269849096358072764063986209296110953513197460753143289698752973133793554395480301841261179498747816355392992476405827177922596593150596499190911086021456219773614298993259792868382778699391237357959125880621690441951319330818061919059789034919856015921192301038674994449713880731821456735787188011329119694276536421825575937300259257356434585738726438258353818105697725079025790233720161452769269420186502156483153761534053774016628710694213303507447656294349411931681116124068547776039057356803117046812044693015531212370948765866030610295972707838594443035208829782006203186097599976855111941125304169348317341120653255650152286252011613596655752824231400781302879498747396952248498724014245360913813588662922654580561723917654933030643746262885825856887238224859063505033517584013422793614772894072938903720978681260219851620119046753342071648085524833803892448346431685903303554720388745921798013686407000173170885322960802123203963214007445057498861169435389702845447340708156586228837056583976899534572576436313519172386837235913874240198111206118063548994794377118467813476239228262007299816280874220281594501830143678046933078423846575408974599955808362360974128190954003460102059744451932737817832813929600445626586591129199721247316576947953214755673286024410833563738467360222493040421040117080310201249585089086339119220045883304500923470305724624786479897518561086497510323847505174948755959722339495532380910965423514775587851638171976330852679063800119837581708501610085012342874375806679876806436139897719083684682555812795684690581227112120609265159583633137991099492496899590640993458564172112502008044449139380886569495423757356515308090168103195540039633169712518923447688142514546112194333960625502267285727951641219593134265674949381294712564171043270438118092950237911026343746517623158545893604459002355744434387640139915321989452564677168212324375238154088)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2515789171526007213897920161796,696981374102783355926363648201103472470021,3050512762226837163252051486728,3367337155829698741366789122057,27585225980556892089276745263130634,3945498561839900683,631625224633317956246090074207541204232205,680623226770473387791364998711780580304913,20852783344124905237880554976749588,420056664647701,420056664549398,3441161375343192087,3477194569871403032,3405066582124800025,83085512698258724226919848406745393182,3763488852275532122107911448607,36750364254892630255649,3367435083691027961789261948963,411053227160635622212380708,11107116056995560204597574851383035386669967409,2327600522085971253989552007218,3050424501049680358193553352756,22717170371064847978428319687911479,4238846938763663436497638008888,4228943418449380394298445015097,479175400939190772727510172608041558091839,111411963968,9635087185527295725046024160050550519210584132,165508926803707541523752864250441672849,4233834503991011490,22717170371062191395060335170431166,22718527242810629592472556126480577,11107116059655964099882212330757098346222594403,165508926803707542704488600155928832359,80757109797160747679154168199754209983062164023671,1029096963892912550338466279336304301484424,9813504039475650263693104309230052132249545101,2337496788107304634501176895886,127620978668848532232028965384148134302,1014566769382877267245338799668667766594796598215515173772200145479727108556379785955770018252,20991049028112084244442807586852465518910195263474213005333659691844403207777438100675684550922113757120146305136293548042751]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 123845762766956283820309032964249704020036785979910249568161911238991173326356137625539497547951049279824835011471586803676351579599919198669487756690501643211630560593002418126019625694821347771985965721981948090190412684246664443880185067583533211737458640189056823629950529539335322038938217717891040785980439293785417266875245269082014729132057951454034862549840452743720968139617814592229167853690895898512914349617649578525065733859878504476740353071398802826816924765627351640592562804059140468560328680433902010987540461262634015869846860186397695438488831536238091413549269085539493978351143185604332441249122744100994504284482209820861413057870128247541143841426351281615308012940089662477424707310345491601160749978280174100964242986460796720157809958320053530715804298823352951109872942802722779787924350898632380538885428297808350210407056773017213000845050375237334559339785562698112704993345985938367638630062875499093623863897711012881516874016587685028283671554627373102541459573571567031136426895407262997218464131274582338332581754625906458561942880095287667180328042854848027996882742600880192736460776857552008585654156384678210765542516392376912794236990101778543085692756138728895090726136113024792553179053258153820627115440458418935757906362673241742974652887773867681102348788966205196159153715160058512252053233066773697876335286188736943807048917845011107334776145543493894861952603139228298765304481305245235036417943643390570862521367446482077720222508720557035947692596596771882340681589988216499672115110431351059352364551246669843662951497775281900028966188148944368111158686791546390086421361161076719733972521430240516430341241698936947433025151934943184604668832941510224137742076307780193771260024063927151989982396576716565505384572902670806087904567800624449858523433792778088493632491228952296795429899821910877771481155358438055751999332252321261504732382235167081917576509291415166545627803476751612428229322266515956162871469217511342512039814752314405676252419927622538156692062298125558733192412619699181039528308713920255811852316226321631520081240134799915035530847070207853038674441482852915453121319743725037490559155867698188411781487491539267267200232411609603807330107102809207621388853948659566352039272764038612600753578655175717738904541175221827490448356196894444085576818255636174664338254487452612584621321093809675643027819706598392113386074116844957552613900805343215050924800800996278850236919072226367059186342331390749678629431866851366617656750800539076506595528189918201268970897054138307055718477958288889171139303881446377890341470751441967655946639812429369307876480133103514180018810635862252449438652975936708208759339531707467525060611447382027505493843301363189216744573120225314307381837001176349690178367229984107805334303517271684579133693412509745016392885036650966)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1355849128375972180161402872406872356727348,3050435385071369669202605419237,20040843140477313840586310675966699,17850550866329201002156727040846574,50022003756406917799954307737401714081804266142223972018072470,302263924956589384564288407,302263924956459640847969176,91547020185,2515792798746638348094641679258,225279077383295250264636759334912910609842157975969938084774034776744682204159]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2159560325387143509410202862194272761169929947386260265797560419902369161392566308253159687354232394307009596071980317335414145055184025456343558166968317885986433072660060693923620355267063261254114828529770572790371064576871821038831695382832757326299359405170121050599134026636715820037621522000260122300343777086648046775242880550389959663185500777861545894097325556831193455387832201280888133672108271598243004822192449149874200668275855921915053868305799193937483736974571033102656139293735132881092131741720678416605088010737405721865913000165214520627742876542163500213540390275654727792894637076873726104555172937614036732203639521997471212010885396449903906465238863174794305087258979861460638915506785708464209833535551793119747098702970323586051558257516877565682628119825985383079809956534776981585215818879934485879340346847163761944437540973580693054007802363792958314288031806052516065886727977677321234810139094430796557173139022340407718576964923857795839213450829982148455036003942108482573754244279985454087545879804718276170026866729460913933628054836728921288928754672640817066179521001677300268452036389866552222625768526695080847835253105445796008332102433936955969828203713455084308568435998067240065092033734238081420753363243494679921204072741489614732855892526390480737516255873745380511289296697472608123469155304761248790562631584025266236639346077726775352796688807744748584280146979225799106142027238086516232417830316708580950271572391549404212746852994236398594770387892241328441837873902603330575374288949404677060304526826097176211776075664255788919951571967260735355884349068306089458823238804867584324516573803423704800746919717301532918372073322727847290144214510937646720342231886011753391303800192420299071481423062690039986054912116812031162069904259665814854237223800400572265121989374091746766667934510403550431676720314588294651608956659391374296145565562303656416657687788359451107096046019629005242811274510272415704244015942672648810392523848111579892812700779125193102347619618766439751200023552745398446835889473399558899042394129410555253651242289094009761143994747522941407575305753626830027621820863854437177543748648570421541215588036016961571966596082022476608755209121270566945118856898907405905947970169967326399553490125576287587213667370908711547090404698283323534896021539765288614734015302428068151530584611302780863514731602789138677261747152819506767006826046115814764254204858550511529790069755270113416678048080371534430268044029016372932117035727607347050316567910447108519760060640128894641956265088429992561117143496965525012801865999582040882835298055581247317523930929676079260589237156012116027513761019170098991841414508038727072641633423682624595797514255969808127175760899478948442496567765)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1355849128051057416772187508157054566444146,6106198640188550071309838790647439157716673013642685754500,91546692741,3405132584228629649,228514579497092237413231762,47611155238503154332840036890778884367904387875173652195224780,3495191382103043278,2179035628851453120297470438622,745364747164505194935987954516956635591514421172415729,3773381483992360453135567826163,3050585306632739090966399855868,4486062474621889789,1017763809556473422953151059038203691744140243390049543,760352448775177403994335935934990915550941328090508788,11240936857089194820113440393522337972973645305,3774797373124501661554895646958495182120228928472156617690471654370815]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 67168967145078262894305866415416436654863004874024586039558224458064480996106716383303104095014953226560643345878829219954664552520088280678078982114626904841503976536066605247249463093432560790104704287304409624238692525735759412753798390912904178844948359386656386082060104152398701102345451295727043487810205150900135276198869835628115285792484816855556002232970163028943042197734320299307660636733452317222569150717599135383945256723123913124208290856816365117417243988707052433766608165666110805888665852344089601733519309246683411472793197775317162599632471847614458840917534490576134102324163991741862855554012333997248864611086563444895990942861051410473110463255952161678845383279095672930565852977094632506385971432529808160494498880813441613734314046003250994731260947567536794538587755090340389612864197534890020763027003304316929739460643483905451732578196259385578896701667837909590022191255868320394937127253962127139362629580249152087257669961921289817133023415914748470996734141139630361581705294815385429097023839745905004730374784147906429668100265095329096572529402389590450136000644815045259396638540395922728712897620534834337635099405028211953488163374726239203823733774218827668531851737107621714151782240586695645761655607045757370183633840816030903923298058331681690923711335582117461969839605266052045059744567926410033588174264175329793701115156136055795874604065556287258994025470397772049032072724231429912377912464850304420144550417584646089460606029716025308783635919048898362412619451727157489768230590089906808002231450424957932137331433813984277843141316025453992994467947958450489428010982726735836236518141935009526828055836625623286482274921322355206328384261485625769971580030705100335607032053844998902232766370196336177008920576842796840057067940094372899408298589795461370453573216280977008493465646718752504268705291757765114266163853640562104667048261227769294180769577989923182278739718730735116583490287453577245454881613745076216099902280508979182812714478307749355735973964961678521847891518616567294956343188500065942146042827927473068221000628778274549504725298178724134616953377056187006139911464585667750027264086664191366240160923135855153577366384132704888568809247530759371136853271144643545229203358372237803361936642239562705810794969714094412030762409795681666522692648135124491449153450859324722956414981115068278953897586592605325525175411887733839058957265270423312844274008138451547292605682696532013456558339684887124034497996676322637649091365185645698848819862646478996417548780125603287997130290299657701597533030813809599834729051509746083457682797245346335606182665427764719533686427309007725025876796615554290527310104912485468096688938423557369370252753208685067821221929709369824484240087878994904)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3773381488715303467134851624542,1238070616704713794514612792931,2476166626755372306944312028817,631625224633317973171051116414002421968531,24990394831930971973065413712326295,24989077542822864908524257444408985,20690524069714724159100643477073565,90989048740353168124715434642218990082466694737834,4485992093530992555,90986728831200710692068980673379477735669957799862,4630261234709573559,2525698738978848128796262707128,3981632896135671738,3763488851094742327615075266497,16949954868446722524024306202495850570158321611,1677081665573561743423397839546896877006798,7847263222147210111563188862399287526906106675186747355097,297423793991231611942416346,297423793991231581877153755,680636520024135472494738018819251372994528,89161145598030347010333639155086502316176254349286,2282765079028117628636532003118467481298947244257167182657510498941900568710492154,1388518229766805388930617243923688461053951]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2011521235537811267162455010834486036485712538748744389170730967676759285654800961154101539055730884657104150718829504932657397614718540384107585179096761939227264434953465236878293398871558078976690927100663347716557983962407675498305301167656898022589136388156779400630397024401262138639880794149343209296305722727547703517064015229405644464975101419708589504581148116889847791993185441647716024816554127632432304461452962333734352150444191089166352359793523164238931788326335685035165138407489437841109905584897256980229515639918808535859429797693248426630540785585001108630511363025349725321462581765904914716284701001410805510172894604302005251110007280952021073876282556306978215600247859693047169393012576414091055608469999596283034041111794177299130523837684800479392205197095269619652535616098058420203039856825273289755177877940787162906658877534129972098755532759936437262299105007995448543687409845705124607895262160613113036407582397150666177342098079780567910981685194086207075769238708395664927355865278900957198801288021646867465541542816364942781274819168538497406843548808521706847308630043006523474500455536450078460267849425211378674250593875298088521124038696610078090032673429733419435638313102450852951741777915438749779680005943791903411919361248047842311594130839199528115391843585183085421258013123261156709037676690691990260381105486031817566279319853623906869223517882954076710317995680732552405378684745531379235688327251948341180295819519254048631484204578441512487162390300852971509444961549101278934980512356482793070923719643806368525583315266414350528558957003776555604245960609068207063770876287222466252453997638547671136964506348407317181074057739761756963048891668548329305421355481774162635323713292793209294242402923347728649104257296075532946924893049452890174294481561431851962968481235316657707852854231711597808181411874176966367030807618829101642774852431782714607990852961525862455173947789212867656023690695739994717520927809576309935135267912535417972811552992282241215557910158623638233439820763582812211551492760329278957396050803439602929819647841208929586102612639342793995028720010785527574054396380738041668587072937767748497241569689029836498701206992046669533264221666047447671712223949038865467704715809419217004340158540330204822151140835361541315010595607551560960347576284546363765037582576535751492504854566201823029461345788681075836516843054802585768027499036756536625752324433296548474365809303409243630292714215978945731559969346125734894983041662398250743637990866060351970776899214801770119677153718575485978463065877026505243629329621470177053570324458285191795279026404869638732950210390104619890555550432943263130417882131262037672846767526046113470978050898366160784806252227809637936113372616563298370432011812)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [20690405194824198951961127488729089,6277847120962875611662393283971886744369142526807598837818,2525698735879398816445969215547,25962722349988821413427617305768021,420055054037080,169496854338429024796931240023366152284,102284439647,388084079814264776556425312,83085512698258720832358606892459405410,58491954872415863262519937797332807782,3773381488715303467134850052199,10142274492044572466615556252676205,2525698737650340288517786054771,479160777565176213654485059894481499992182,90989048723993027924195245579339891527633894912348,15482488220222733561068296983693189651852660617436810581014475119703868041791038861802,4679297180891680337970716789773445993347842597834704624978492634842602990438930943689862134211329239749898745,421300393955117047857229168838578103063931091125451230299310797311]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 17577526764470561311833543796719372611253432640869423250657324872629386234504407332082146634262455924271217996100789062646497791600866631182071948817588531450132869206888094744755675143411265590949016621599703225441292752953851359690867727149592437746488772345970312029125447997663694541548108386284257182710164093008676734242983031436712216794237123749146551965924062760512279647060573761832976165943832639047737766208516267909023198312832656461396152123487706704234232371731601769436499075101889551931235515852417122880374209289821731489058827980401138619285353996547706304486941743083387880040837387701023960741331820003424518296713565229021814490771807449030017876095230100015853136116806945544871811499255821551882849300699171096064078979704516471063230073985008564681863904679261770730879044203579282166319632245016812332484908240676310511796139560376627435607236266083480664925527792777531164081637611615466721812591605056085367436245939873072191360347456758741890799979408415529525060513549297687003142321042830542323114794887953872323341415087752838053591684409842245440690152842118295938076155058366793745420761965763654857891517472792219996239281097629177228693183293807792220130851640712950251647772518589072075021019234499516397546540849494319412758212204417018995609573655020028848081563531745666329265315458552531319427246740918912262070814195217113648881186438451850544635136001847347901429506754129029372855840644807819660898012290755236709059374694326274891001024420655829693022657975883824417259173502714856279383094065089922091388895678551963449264364543288906870752623202065070644812321413183720061393844857965508170147837737558022743746140661052751180867348094712247235207788230868906131048872951138806114737776101334338016775124765341234635157618417212565163556741145068138146826617052934831688977137749156159514172919836057160617722677543100963172102244873767305119113923282395641751093752704966574359021328491886722524327458321295931599676448392418103970967589312477440584417545954453053739199510292521212685147004366976817875247682690390684819693733001923432510731147022496555480718388677789776448260745304080964390886973859636497971091981230685562518775856945155797655547482443099317954142466000908826213322079430693269359265205822140802733810223315482122467853155032724954067173309567357170644861048278716258287848955110019215625973670289550585437840341782489639758573392647316437729035242995553598535345442114888489556023429884835853084294913475855980135890200386138824628438801553703522286677240559142977031947822409189453355138641632915524707958852607216201134487094760510055690164741409914966702850077671363450629430471849701430606226078952790193238271957672061442935614775114241600015193220180903050083460930453551129399342116122098932259683753873476596286128)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11107061611815555166527739938884264102494384672,6277865080990630772629168518617566557244867842561859695171,37634798935377078825544,419653683679176512332771881396580536635124529058360069035955761756,2416693515450935777973206397533,1355837163052063278088231326729863036580451,2466271562870555819464691692132,166171512421961334492270897514030969450,2466273986773087368662452122222,27610342283970881305831112152499289974361833697270926703112375346333659799,30830500685095894743743472703779480,459410259945216385786688155,3773395991840173693419876528796,11151701218493255303192532865071598854937916085,4594091650541367991,2416693515450629498009875526331,15178946204002328481498696733896682210036286833185615728984045194679542535816352281296,680641836936069087299856439982575864918738,5174273840196140747095244193829666519320933079,27747505077724918034507050880021208,3404848875600491226,424454707360475,301056327464807405661336287,2783031875433786386051299488480,2337500416951015084196998034146,2337500416951069133992012165860,3495204576242578150,1677081665573036791560762496828380726080239,6277847120962875611662393283971886752486917026892555891449,51428123614927877010738325782297696288467543635595195709043453,419653683777363992234257180621260773018264052172919164763599057794,3892211644704459556694327899012,3981663711718683526,5575817922198589604012857058586590825421779847,149551212635630596131602495782882423692,93181836436012361154211636524087030428568921617319,28162481991714126408825893353347346044236071600334205755732289039897605054,51227256320479001575484698431362470477043088085938621043586026,3437802980115807855428809119793046651889851532855310683036459624707071]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 985410784929446891671336880428746204075375122040513014543301121188942424585053496640617403848111163162104112512912269617878093147828416528132284851177582242781692396695165311401236311398718093517874222767572134801282794675046078601292703874124232527436997827416162902745833587586052226277780811928581924131851917241644575451202318475504155767555738528720673791533608952459107083581026318966648629767814214488128620669061275099450594855842708046856919541850140509814508507067992597176223643226961450770121974329875903576043649341910055315910854496861659404044348759423478815067838485634286730914934953473429891307105042895913463374052714979858992849135362324603783492000732548281185752442478150607492067900380051859216193051257825906369442807530896943449946363361203295313374397082617109704685967144374081613997401624542564724506389305164038250124282661739048710888047368823735745974108778024072860630569563762811164304419301936845975871200428977127247464433611328177913978789594315459836550630661319133643075608366277642413036464451590975991319278905074007004879767743604474968571871744541340004146020875005727970002935838999638089550051853260789474651657567073782547606433207001444679141088191890624464978305495390152217452627175345533490148628303540608847818213827146802835375183721185604778059438738312418283303869257664994985344426930020920418234449741600387693373518429843074083106646799534613186466799777794896029288888907608572061323165332046003682356413590880317692286190119927487962632028187492745719173044755012873451637997782344517287226485001611040061166122120233075002640876922011817656666770742950790993009479707548328765409788485059034163748112322164349068097356236191989503524854683920409768789713974848396337149274784187353772938531839928017924874479626767666093411607556060647204335726018355944315185148512345075064372667585644288492242845896484748908896332698542834043162032658726215051815945399828638980852477244498213233120045440158713196446856606110104936785560265940806868096698054041754146753198302737758107103275284588622085785269221769338718137055601521943782281690865747339359972670183883616797488633348031220318272286846367184005286331290322193991701408134518215774105106129724817535521280757296945946282329271953496880071598984537613628023605296816806489099512069238321236296929877165508778452455106073940337483980546128425810636023584581526790861216238471235485105829948684227415435055465779232508460389384331646506307013553680645913051843118269897553258837482617905298454429018195083491422599002942960014175872691843833026396134774624421205414011191004405855128793502075868452988835746097366500697349202394629938648522565430972408386710802883647040641064184277629403384274152637899486204073755308826541222698917184280617569139770526684667758563109310031188101493949367222600138900039025707041963777585176903700)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [763345603950008771442371577151045237985546745169753512,20852654575389310344099973590594991,4053699315528316336,170159439827960024008608363600770086322,20771663586258956051042383610951093,20771663599557582788661073561957818,8544974934161640213754641041688567244742192811034844390888170191111921422017356069297329729222108,422944894151601751626621435975138961245893565724991600989686609407]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 71914731949696316602639330464383397726563582350854659401081852746432298425440335065101739124968187342103678231941818260318677248246639778319816117805621929195960083261134956511118890401933258851109115006036772492954996250252793705057993636108548148299267757536575583130425146490272062437019199426884551739555668953869462547300162182625873165374319878463721590547830988624481630108552478074499649870509143059060717708223966413642028486298340373348189557749055115354347534951806447150568001629202204779154393967757665266634134441970877309638752293313259827254927456628840108662094349944537764211467444554395504670792879212273043034567380738530673561462394586440789549237325947209579727054215871802513436599428519432408321596160075192447702876797090365745098685660458301243530254743532001670592000292146149330681574322026661715892721260565091641028696650249099724001415947838902199400391075600893548197501250750522803196806614735391707667035845181413892658239080579709712529264773572254355792938724299962454541819125724679798780104130318191090091154313741374136843417152284570774743456485799187000887258923273693385741983607991888300439599828380704340164237170557680405879277478280978755829553331054123163144603530740162664097768929714085211067248721625779910232459338002849899856763360303704272860931153380351100080287020234167653118368779826310008368141635689073563158552016972306456267721025026364624067187034770573951201480381092832578927277978399781241670108789214174769782859801358314534055638325346992077536771267668666534526353232170487569432133750879598818166730511993744117368981916445582006975641305659512981849063352530160156952916237335331938565061532320726476527981590099111784470711901027668603446320396165444880409423434639831889732825825750626368975468625101958447162028410581344803155376518430791459744320106711623900234324543549080808516925386912266074216268543407433008911925173990722644040938802756545718990445184431090458149615081303629604645999210263616904254825652037587771686694351125630031449289030940514279437173610490111539441168107269538958589430994467108211071607926303146927017199095638890001563921992272726823826238489146804012478081037457608861367617905524397016019833240619566678341234390172380518293363792306770377087220412842784209519192659458012690181653182925074420562619399892326738031091039582335825588533927124082706989628679083483073087613092546818302600873299528137746709207683155161138424597570689861188426167952550956551081633628352402433213337014778322068431319425923154472201260246133976543579620534646612941589278221836262151247930443141470623751264997363336577570983786399955221992388911854127390965995608147843189897960580362211272837279579621350623790959499414204181783105333529731940288566808)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [25476618072535452682366698172790334,90988870318031439679210113293593800432533925967743,673505631582564053757400318298833633913707102229936004,2436561009897564925002291689349,2436561006207351335564747028360,295012731564528793050822538,1225123533180988436930003506373037577385885,90988513440725527050240563934082476461498299627428,225278967157596090965504053902078415248643571148408347626142740074054541424594,3289501878471534560563095753887181847231065609697734210418097515706367]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 281267152208529660463661735181995492255197526956805069640544746633457329467732118037478462042052685530014266606157096217006512339916643221505445966511284679610320779473438276707225207444469803299853384393935947442820235755203725042520017936168641283275284339273089481625360994402706880665603839682391016707849887634432895216343560281963462276080356023283438373512477425701208479776786061934667159245448488938135873336619979260727727480317849456757122387945282456677593706503817582936319219269362449995618675493339140288767333452799009033251601370532583201607646934902349558630084054448505203275331410348788855539536634266249236266717010779864234931671236594590816680190381730963644095053917507800538808633658185786356329517673412940474025563070591725833709143939116188353203874544272490204745249033833266077299098951705087153243367487367492970595819628405654401599856034895492564641570068770257320718284086827671088117423211723618054059980267424013483010606624129583159634874730288523344794060186493941682887584365119593872145338500831776880368080940474670474554623554179607342760328405218195789256813313866518924003023475120639251127883252425370835334543657609813221672654660907708296002839533992546212516593423707829487308722261317301098212217655920817311041209004689571987745351609116866263044999338665940787080157769238734803547051572248976352333628640063901224791279346989656828678802369890358154689032754620011902824020753052207407405369576919595311681011527183997163088388968937077746352589774191752458507604552482000111638322475217197077121636562197389251508899651569624857454033729775654164487302596137755491601100148643286228165586341653993760683116154970993841843914110105618506346335439889839588500037356597118727402377417258032092161373616965161877439544872502841888273649372552597174331421899598467994784563298176528330875264640494235918613564206122001040137312869653214587627277385167657161054277628974394164034559618105689897154602944257757853932006365908925392558564405271277048201865498837388192387617739455527262545379578741776978199511686652805244889475885269539494456682295966550171847592196305333735974344070913673793563905887264438340579734196371287942812794773743987121870517945370534551801332537907658555622774719912563078149240949750675621223221574082471567120311158374003583657011123360784228309013539104427630633785608606904166724209570437232452221443251032471381775099613905912487614033990453735857320138097579942701682207248820949386290995976539800940142938167061312020902376890808626298208004509623076882018793090599855559993638461355339708503160042134204223622236069015317754541827297843922312914960919824777631521761392408011548031617535408900814148304533266693971879510646715636040844722102373910727599589891278456762714518478200940136292)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [745380825645427905344590998715154333726730780914661508,500952142950795666339925174442094353856655,20528264790467068933037142315546769,261155133526665655663474834,24989077512599571790140749417953429,2337513716020654704630604282008,3477198968454854814,19960307793080851865634168985761951,6106159723688014537291002657948762502658216853858051078541,28272909954657347756984326307516209881116929505178349676697590998797531543,26611551483382469358255067009431961,3426735308124878348801060878748,631625224876736602602591955867212171590046,771865216301471,696982038960229571456249568694909457447350,309521760167585559623285177,421299188310165258659957380125246091501085144957496071418186873327,2335903540141116923908563077177670531594751]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2864831135137767686333078377484460437110581577825739730326277723878087585775065731267241946589082645339064634400602158072500975341466287399493222141030715806814670095766336130953666805288254906344651573596329530225177207824199110970451401645041291098795304265109287622685524108722642226199321125555627513306822302331574769289427105396330648982821695123624147017436453804012150801582541960072050514714143029596609155493072203199263877668655555006456163333356314829949606753347808396668929060167004758389178682723672090350609451939230087769390118421475833914313042626565144302713024980052858936298150031966714909298801990977823096894966960093201528415519455566534968568384812472427421506058089689423982175879361496949788526709392076155093036184081167610932817448696924337073372439864089908353443229877330232592480062195734897539082927612252705353438201772718810789409982291782072653675002911390403659793646183598591889072952462587299598908532801152691267784228014173191364297567380812444984778494614712245618249319682892317247651256489922413651005754714924921960461738290065867219893522873274225282818828392033300618541245802681808445180637133561893187032333857838074363028272955916047716747896297633845280123813998411624213146305125685296253691707266285396095723798637942552752954304717001841941106356269017494548698604080246773069707728914569345183745071012896060832940617127839759087457268139973513531077556037672696766216394523972742668077218709363009676457285109666231946756802470910811784283355296153518642186767096791455208797319570043299273207373287270447466411217239360962996748041358551693398574398645248706593051002084357318249254925260771920301818380561339169444943973021191428202994341577848782391733276881343734701228545343325171225601739886227571011023732854138894837704995507342979157241603661137722697369653073841345780775002639530630647776403428689220078861835863231658501341815728613415173826374507957320194765123487382485068829213332318091913822907135332939061458130664594693668379060778936104607994313801246018112635734327903656406408405034343112077412996505584520989767084656734145406254136130528849519740523033759871469190993159525603231025335357045422055012145817287758679521331602320180387957510895814532826316305445425440733607758712402701541965862191563406000157794572424965435577359757486908865600685574189285280908773039676052737325764113053537122071072229489729398892834096678155880103309322366077114611210262205135973107499676218242018736006601129435296543990957287802551368186239643559138897378259705072780357037915716382469259692261045700356364380878602077822803372307805570035680405422794902420902192456430641820424558558091767821422169017204772043165333199405245836795057332222209301316727495943280018273361995784885137557166564351683911497)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [309521760167585565529913859,51428123564025600298138080863767245895877499080581399941266011,2436561008569309299498160831069,37045548197671538113119,33797930334414243969633,696981374102783342633197795423551758416482,745381921771579680271021295309926816346289898637408867,10385831787686507598857894107953767,277818063068333778743005314008912378475,253228318989209750445144801313756428915,295012141214655439283829364,2545511824679017999915545672334,4486097646648441487,4630261200081402514,295012140674186100604025502,16994567207995301529751620136513485849093618405,81756933690058687489693772617561553641,2069001871613439331491209910277582359247596,85080571874225819489404729243267119856,93912854607674013695190196097606889181143691311974,6302187438735485950696393033838486687695785609560372951951,5122896733188665578331814881677801234077157689003348821404901039553437,310729504278554814617762739,2436492093598800619552056556468,5122812811249567309271131756841517157786438649706606801893898423253974,343786148328583453293421552870779798054317051763278414573061679543161035832297,1548275169507768792860668588929099424069291137917287077601989078375721124663796205129053125631]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1323369375206395512386150911844975251747419844735050268562920364787231783754708437820294021864898104661834122755807379608269621618657574828474810246835183495490996136597030299205238461579861591065766355517240220586627373933058784065843131803619111815204006245041558538804866157717821604883463327158654915132920265229047424977513657425510877961129461222174793301999823408858668140614665171987192259398518438850913113780495470127323304385424066827033290747595337652082919628963569540678572128552937487713378372469372821349102237325664509316053244139059767964679864960297820937447922578301232628095241337331713004081371936793789449879917323812077461641867803748890136783873616716382970791120371717402524472798034962865325214269594408426019163223799610509115156418778289204285741813689418107164940300420449079066185310154857627569443413375027111216315756858810780418391688004102444147092592955539489448965729974485627498326278423211822538465095478962533525150130999393718848365150272976639708306659750828385714979964911102423051071398531464258948244165100698219697658692721959168721583546040807532626634810425626236396487979528601501871063442409535665079238669695046764677554579925043410076078546777623529455647239122407476858555060094194386690465393904371191461481057682388844545442469978461434043658202899512829934070616081830670693091899186967853426279882131862190487095866655590465980271794221995109006731326775651425362281476330009436327428353385565520168144499902298970237167510871195929965425383248631566025706201149322982272187897608003454029037934946563314556932826475199605771674298927107249988447050735018516651068674894914230966331985754390774838434431613520298630084167418032785946369551106585048907619760559191560937093847720602202614729163794108084644209831577200096800371805561788677352161933607272570694131939302017768361250868475142896043446234904500115813083115965975539484865875329310513275577934861676560895729836980474971753948407938038476815929428231391467872693978335555679565785833335463478762720425042299963930249938459227076811294908065482203850333236738509352332251731579644272852076299523122676914604719141937766310244334060503567878732435231073699526039648775459422299908469888423832987699907438298406632257982734418761207449498349989333452638663274662623006438198786635494076453008845062441182819504744116727150791528063363361859375070681469476867700493607343481833371926373084930748864937338179407014697995229105528806101358527824508665863794851306654643953001083580602068025604117075493939658492661103157035830759041482727099013367602535705367268570689857876899543710211000315673204733247105383638258781840848660747601611953562850537122046966584260855673578405608828963729058478762101594454459796174930620255964408534028444249511520273308137596568180026863406623393387415838643764820973768387656862611554680202921804306013)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [459410703171492704633404455,2069001871613152124565949701737520034364457,11463612144295323096011738458795761696049347631,85080734133473633892297092431633595444,3441161349841501237,28189993903246584495159,3773522938349455219704350915642,37931045989392084646972,85080734143412217483144067690113285181,265994379336696616186166334,27585275496949537648837711522053183,5709649634588562466685457512686467351556275382,8337533099776623372918354938446416486867137927316832402863,68301169248055972332763421004715916797547383072248340322860497,559523178504594454003852166604366342839913109065758311250253200889,6302370043502833971097598270896184381772156284410078608895]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1085363436144586668088215613288974072625838609680761164933704387589257616299895900674394604032471813711083797736519846708196257735961948953907914415376340337735420837942452780534496652816319694347629808021150599331516331301310604333255689936394434539903259750048768855816892773754523291916275330527303567956703950936316563221712571007149400936587310958619699484265673142928674034968503345322327076729893787395731751085172229420459587621170087391865533058019296978785928303980589873708493390340953651407894572884101589359636583812599233816012003180991990597695043294912071557984548075805866682339864455081004018141521850616534031916566016408195651867924448095691550966827073313242313883716603652893874951747413424063162842727525643138175785529251379993180569364144667643807934127869811755589351263773416614961710312399358530100103024468200352624578273431984080209710604479048553737782829902389511888649672873278476099539020102773734418794959346446741181924835970677865917498571662697119600977029962894821727531670007308734794821665389187948892638566283505645414581299265476143788342075895315893579040418202031320585988181035746780617893454094840408208397123090474221805790231085158694797060903105749396424426420337290218614200983258823580280501151991296333326076876414372787167492356045472368298702539776157991187965303617968266193832717318403159860763660484432536960643409906445817089884919845944450411158347996687022258679200410617731104300259719090906041650085506017862589872027951395967712546913110667202442666956665333865322024199248325872079093518965813048382615912862724574757464931915940057778930773567060428349097701549629232412970885511122810536889042368965496612254195943535871747861323440938183710035755996077458241626752172840366684331372133017742371363147419041396809663302860411197534768021883526890310683892752982309139519183386983207845702200870940742704260764098783606592008573241997840807982867120482741864068939029693268842914871790296041736476106488167012270253282740791627704725113825936242321766787582922452230431332567448592054905307966383821975502158813113537222895313933079557405863606889780699387501382889052063583199928568109183392478503128634352513991791961172330825714271664111212363506026631777533730151519161561676859197475613619379935376930243411459516774128247986273303151048589357002637579037274603065643366191345518069882766314718935911292254447187886867114618033719435314704803430447626210253357803959117512692144305790719335922013786184416222539434750028000569524607380038882171207779948882435689216296835785600257640612485500440425100302323386117578427739374947385439346478050066673563867897201313004747196642278310836336923399127194412940895748705740440195690513270236209420534560992518531667116899985952500846752297893443154436768042723870499162036140)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [559523178504594454003852166619656684166501190581561679670309174914,170161468098633368117965378314683989636,2535573241531235173581372374662,20771524936974556106465991807516297,680645826161618607128144934023746280013452,19148823227540670943955797674999439,19797097640466065464010438124125842,20771415992206026902819713298382498,13738653004368069522865267968361663396355817123,48111000214426741816996,106577575589,37966976648914563012275562959207340141011063200890697925934773,58588048203174784417463,82219369823217111641522252034471435894955161992932,8430487556774307931507432119628949324282248949,33913100087572523981766689873870582,279557723762320273594826892651972800268944742113025460244806363615605199519508,272026167465023316925660952,30830500677838797690850598039502618,15741031743762769914179833382977307,631625222361400860412625312357990850510620,31731876996959236308766,631635857564570992787922419908449389166369,83750451303846196448264086835042696999,560818309381928,552017921392425,551978998251307,4522100051629915948,4522104467393167149,560818310430510,552017922441007,38655737648,2900634826892394291,2720490848776896310,3441066791841644344,2792548443888697147,2792548452478631742,4269898486992224063,4269898483770998592,4269872097102544705,4269872095491931970,4269911669321383747,4269872080459546436,297422908439403290253016901,229723062540984056469471046,297423793991205219368386375,261155133526670053709987656,261155133346521670568656713,261155133526670056931213130,222465965343991384744148811,261151591571659518334746444,538792911585102,538787542875984,393639659978578,3332778084201676629,3332782485469413208,393668919443289,393664624475994,3332927621004803933,3405128181887942494,3404862071351426911,3332782485469937504,3404848875600494434,309521020027724687729770342,223660869926533203548225387,3332804476238839662,223669134248026611790430067,3332927624226029429,3332927624226488184,3332782482248187770,3332804476239363963,3332927621541674878,3332927621541150592,3332927617783054211,3332927621542068102,3332804475701968777,3405128185646038922,3332804476239757197,3332927624225505168,3332927621004279699,3332927624226422678,543220754497431,508035310174104,4197862853926207386,4161693307070857116,295012731618618159744040861,37045314008274439389086,295012731618618168333975455,34831632582670418067360,309521317409705596817260449,37783111678449780801442,297431763849446150641565603,309521317409705588227325860,280501489100014571170840485,280502669871779273676963750,310731423748648021931376553,4576185047927898026,310731423748648028374876077,37487801487529836527536,310731423748648028373827507,290177175949918905036095414,280497946928769688545804215,267191054518403959171760060,4215815705018679229,262354761052225875019612098,262354761052225875018039239,3909388385118863306,3909388382434508748,3909388385120436175,3909335602118279122,3909335605877948373,3909313611885723608,3909388382436081627,3909388378676412382,3909335605876375521,4630186459330002914,4630212847609855971,4017696910007615460,4630177648204595173,4630190857376514022,4630177661089497063,3909388385120894954,4017688096197525483,3909456565845639148,2436560992923785840925771284462,4197574774363537392,2468130936211652595,4341929662417747957,4197862853927256054,4197862859295965176,4197618762345889787,3549056429096976382,2535567196016621318508112789503]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 10869739811928782778850532391081933074270219547842882914000538086047670619217998144205267021045560371506481290603615144349832091716506322292178578447992293946396276307617551586441168813312756028029526700779929271647872065561322610068959151374301358368773792204769813593572916280055090160610955317336621364454307273896267632060792387073265816929416902460921400784628423633113511576838409286124055149488408981824885717398773401040391565470966003227451495047426726491748010091525350610260262606541791687096925839307378363906610448352649855825512211795632621945131378432925382553490970244915359448539425038441302117047124501523199067460622521929005068025241665137592799751304407367704963424252818733985486719762153669523189134529212155309478687375197240320364630301710793033233949464527877261722101791544170940462935227169348653243800019376162251846919288240749970727143929301618296476251750931206968658864978433064131368943716559017350011628610104419692032626946407276612493979013956478767322412876341253537271104480505248887726759612559658172322972950372618437080629264911395852800120937637954806133550230030651466330975430212093976705803843031483991027247989655308301220459726155463736523330188164569388401503507198639652974847576335087097197039625930030351202546394970575077368234945817588240739190040167243476318553728306637077969677042568424057156783377207131390776166270906930338628114505826132045682331015169623317748983349728856560400270846608330588350039140302537589728289681292092464764757807460872518982773846920871516267925304194937569387742069726305485841220019547166159432727019616332088358322634798127736119337552547461433008473564991674285473154771908209900899291369975099732806654737076260604497651632946602975045395780138315879127334095219860794500582585904366216878664933184488809270129020650105113360291694134115895287520020695932079389478651529774245586334790770440726983865892353870638482609292394979054515779514155268867752570497613757656579116905784065277666387242262100183110724395390677580771144341961185838017488680801859000371119592557756427821726979697720717276757134128442864427510153624344538671565009912169997832325800151219535880549932683067280019028043887956485626694135307229645985615345730526349578426558442799267605928374888290611556443722010446081025747484168224991926764680565414522468584421091957126958855420694659960663344397164171232148188288793299644919225227181814184605511084513494175689309470972035955239408453175935304475577316722622192278595566826587946193891605031811595281916464357236832707127706283064138631389664781339096394272018508714792006883853896270390798101732636291880360253334737863304629706756453838411681955209325606721559160436914340546163135577976693937667819190453804558079652448767631936419605578157268685389979949371919740398705091444108572139380725909056907316337474529049738988296395937639692865673826335484690701076346143223608959375227635508697346487830361216380519467564010464728374748649212475307761069680831777134495251950178532595163132873936744817314004653678967134188650743296411338876888865027888253314004415354905537062199598829117820957536941915739334015948995169152113302782282608085194080014554754164457079712461140004188513935827842668600120266733316642341520419940515337891232060542677)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2535567196015630295672784437249,4341982445418332163,4341982440049623045,3765220415117737992,3765328172625969162,3765328167257260044,3585294136009572365,309517775202445088764477454,295005056800169633320157199,36455018197915733737488,280497946748621297888280593,35421513947496210415635,21253189493394981175317,4630190855229030422,4630186457182519319,20852456486847069137667561306669083,3765455728054517788,3765446930887622685,3765328172626100254,3765442533914984479,4341929662417879073,4341929675571216418,297427631382417280946880547,280502669871783687829602340,297428516934219210062250021,297428516934245598341316646,268413411711666180753932327,268409573888082166671753256,36159041524848068870185,302259497161586142177214506,2535591376155876604254878711853,2535598631629922379988544405550,229722176592764179304955953,309513052187373504032686130,262354760872077488655482935,35420937486729947168825,35420937313007109980220,262351219097215336421572673,37487801487528225914948,295012731510465797989482565,285338963446048150155313222,285338963337961759098421319,285337192450530682981466184,261158675986180504375541833,13737939684132043402320228223042015480687542346,22876593072456439087181,285338963446061344294846542,265987294922175630145372239,2535513995013696441138833277011,280497946928765282983100500,280496766157000580476977237,280497946928769681029611606,4215815705019138135,4143749314888056920,3585291937254785114,302263924956694953518252123,285338963446061359327232092,199496669594750504970535007,3008760807616200801,3080818402728001635,4215745327683518564,4143678937552437349,4143678937552896102,20810305385084497084522,268414002007485336626479211,302264220284744117965897836,302264220104600132871077997,22286297262105250480240,37487225026767331508339,37487225026768942252150,543190959210616,543181831356538,560817236557947,560817235509372,560817237672061,543190958162047,4450046854564626560,538792913158274,4413960886699573379,2720363305428074630,2720497454436597896,2720497445846663306,3441117392730275979,2720490857367814286,2720490857366831249,2720497470005854355,490422724477076,2720497470007885974,2720497470006837400,354083282632857,37928757881468377677981,267191054626490350228652194,393640733786276,393664624672933,393668919509158,3405114987748409511,4629964325499453610,4630261200082452652,4630230413756874926,37930739474106956169393,4630261193638953139,4630116079847358644,4630190858450256053,4630120480041353398,4630120481115095223,4630230413755826361,309521317409670403855237306,4197854083873390779,4197618754828648638,4197618762344841409,4269924863460917442,37487999839428291084484,4341982445419249862,37487999839433661759688,4197862859296882890,4197788104585789643,4197814485347745996,4341991236142776526,4630230407313375440,4341859306825859281,4341859285082587347,4341982440048574677,4594162027876663511,4594162027876532441,4594162026265919707,4594162040761434333,4594162040761762015,4594091672016535777,4594091672016208099,516831403196644,4269929244058337510,4233830103796564199,4233830075610841320,3008767426697642217,4197722126369964266,4197744124655583467,3188915809838973164,3188915817355165933,3981393200988176624,4017696894975230193,4017696908396806386,3981393200989749491,4017696893364420852,4017696906249322741,3981393197230080248,3981380003090546938,309502720425236019299500287,4269845692180480256,4269898468738613505,3765455743086903554,3549129003306991876,3549265342748836102,261158971133843769156976905,309517775202462693835424010,309517479982482315373723915,309517775130387494726549772,280502669871783671723475213,268414002115584923433713934,17850659863081540034744737921220882,2179035627817300534069326528789,4143749314887598358,21253117435799869374744,20220009565928624537883,228505427822304281140052256,228505427822304283288060197,228505427714204695943627050,3981597727599247659,4630116081994842412,3404862071350640943,3404862069740028208,354068514881842,354068514750772,354068516061493,354050261139767,2900637035579326777,354059924816187,490425408831804,354059924947261,354084356374846,2972595670350053697,2972734221700448579,2972668251002782021,2972668251002388807,3333026599868318024,2972734221700055370,3188911411792462155,4089701713528897868,4197854075283456333,3188867411731562831,2612389060799119697,2612389069389054291,2612389069389578581,2612397866555949399,2179035627817282466891573248347,4197792495115190620,3765446946993750365,3585298547746292062,499230627217759,499222037283168,4017421998009041251,4017527552736051558,4017527551125307752,4017657310945821033,4017527552735920492,4017648513778925933,490433461895534,2436561007091750048834761015666,3440890868370456947,3441066791841513845,3441066790230901112,146294192876287137892548987,261151591535423987359957374,3332804475702493569,2139382853850444941248200196484,2468265076630241670,3332804472480743817,464018068947339,464046254801292,2792429696632897934,2792548452479615377,2792555049548398995,2792555049549382037,464033369899414,3657351731121373592,4233830103797023129,2139353837858769817989548884381,2720497454437581215,3549265342748705185,3549129003306860963,464046254670244,464033369768357,3405062204747039142,4269858886320013735,3657356142858092968,2540322680331977130,2792555040958464428,2468265085220176302,2612389085763617199,2792555064043913649,2792555064044896691,2792555064045945269,309517478973429688373100984,162183341369548619873234062012713746875,20284588632009403533236806792135104,297427630913871382463136195,2139382852079503576924496347589,261155133526665655663477190,37929946884537971360201,25152079655010832290711485105258955,27892467945729763983821,2139353836087882386913431929297,2139341748011178581260812173781,27748544996928303738858237084254679,4017527549783032280,9857610006294461353240531360993713861541118426,3495186971437515227,170825595031423113891490858357258207712,3404862069740028385,125624054026220856486107697521314939363,222460061232799144765309416,1584714380181513557326854111723,17525586639744207581432815928754669,3404862069740028400,18012958763662678334740471512711668,309521021757150925104628215,3404862071350641146,309521021757150927789965821,3404862071350641151]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 180602584247584132346569262240195421167443442397426060938593189435084267307190621611848537127954326134166172203060627691681840634778154643785597572315881131080252058513420732983090469903972037403230861362935790077976437221124377874955571395296605931691109036257714089492169191673606053485497778774559901502854118654273908135424654170475091201475848851891827665031175801295531394400445602365840242446923335009390644736578910586261538871499401079432753787195300057950359356039595168712603709067310334435910409054515205238463709954369557983287922592855864324304748019596268638609457420713920369642553539267945545034995489538895546658485581383012243668853499525426242835782268698415597715058079067573955319375742963719336185733535102650019499594333753382108299000847326010165503755795723935478698588725918137084400891896480994170114164058200036000889947940641590567085121921099512739701697256001679263220013303396397862734035643647423421254601513106740045732493672334562896896598941367034004382510074172025513731380634034066364813499681020336427174401126321488935200819082736222781692262965448620506291763393451960604195565932912831461889340927908031843945746492239949364766106110029072096068743550802484239617157032787850264192992574280618317173430875968263389125313003959111591628594957899019890737497782964529878652454356717675325957751679069667111647972228884689181996053664565673963009914121621756184553300904251174501624182691346937087632182497617462220550567272038069777435360092314500190303489895673691971943629149350503426373924770661401460006242321010231642104920153781383287943292242142055531306690907017807584653626989946001280080379436511323698152343370337987267789980394751374922486647202143346376173423590173168520233365902227175328363346559862505545559696317045165357773191954575731016076399657934012076946839391765272011502873182981840855629179019265441925758134063683216406055196682259573287317768024684174599136972218281421329657865103215808944104500083656508112546031182416058623114063729313724217342134336950682230882634550327718605673017405186998877710586092121637828515439932944884438121820801179220843385552634782032732637723147204856424546442940494351534918352135075240206208306807581111978019857493152755870366674944788187421132225890477366534424695442401953420571728404763375907898215720589269148381249943333827989914630515214143073044522471478307407615217703642128770972199108122938526119347954329308609828085528339497411217808650736442851608473382309848504851424580672350809420313139618707090079111807793275976224012641179622834786263656107083418456366375689369280187878232846773841102189859808445131360872414199118020559736651752728154344893458356805913479676758917128977722189508386692556923854809306034229795958518123322012267039720689312676953075442304899533182700778193192083736502549708152723113316144927422263179664335252532865180222002385047512762694216038847408203025827559705799281476436272032935893508105875845665894948571599190967145077793511539258336398809988968331182995704673870237753826418251528496124316277567210312482727810688245140679768964169140766820710317415199633000000022141509139304066945906332728186221349518567790514310760126402729247365766876764588990056613267795679178330588215262890168491206341275848004852748048933468573995448112814961497425898630923963696474443093154692778005056211409672399204343265834521951470738710941516973711962626296604637005899158976499671378189088800220415579769606113773574747926497616692688183744455359665181691526421238063902000982252120342282036344351217027769876465903041171330246590150862447141126425144257804828242584249949995688445391263169711116686228849482214884708674564344425587772201997670534916490898658844291730219322111756774494948629408558643817796134036312128400237281127750967551548829439175120219578099654671544634608061949)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [309516889110017674211246594,2139397364501550806588255912454,20690494356734156765701078369747463,2436561002369383513182115217931,5983449309916810807287837498557264381515725521234943361548,27302712593711668838926,3332793480317780495,309521315175629869766951443,24989760928045218338350636645237269,2416674169685748320179273351704,295005056800169633320157721,2545511822169612144587790500379,19797969277193294704632836549919260,27586166844002296904693072131670557,6277667495829582132041798747632871287968697864136164164128,228499524738084505985401378,164174992446969610918478687743493194276,1290476360716526900138553737269535292441126,46773628239753622260980379156793493830477099713064,18466046121346437607035682795254108250327106089,18448960055855536816684,2792563836246082094,2060145019929569753386556736048,3404862069740028467,3404862071350641206,1822441187801892659975221428794,166171512204029479570265029325223772733,222464193483646423903519298,1822441187801892629188895851078,2079954476934089608549567906376,27893729109759568527946,20609364645776032742297244255601228,2436561006207351333363304022605,2337500415327485289963475845711,20690405123490049106795795070206546,2515789166655327976968508686933,2476166626755210054181551751767,2337513704212540490127936209499,295012730951949058270708317,46807490009046999506023067835781826460519088963852396332499634,19960307793080851865634154219389619,3495186971437646516,28632319499235529212598,25476598208669849313313796998382264,51427706605495825898164121476671346081631206706246087479706299,85141837716631364120080933609152673094735423259446,10393176385401543380802746469620938015570838328,20852733816849122765964839919567675,8430487556776011743042192549489532204655231807,1832254024806978352260062036800,499224182965057,1677081665330152987274858513061011467813699,3050507925786211370339130590021,499231700075334,309521315175629875673580362,37045259718771126125389,20852654572968357435842393868747601,17850105197033397614901443678716756,2436488465935195234675234456407,310729504278543811982148440,28188804814406493586265,37930739474106957218652,2535569604864105482259440485216,86237339523763982451285734233578143118964148323170,170161468068920387845521461627902116710,19148803413243091079278922145088362,124239058515954729920215559104152165606783059641212,8544966785022784801684428797942630462023769141774644490979169903063140748072780115562370622440444,58588408572521720562687]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 39958015992619184175226487891214883732293389899098372802912995460039189194870173702762863413458235007316780742111967416375236901054652581477692567447721311067810154241863634792682371870329992397992482355154903653056994185991941653324426621267710533638240719297183390231597416639322298220944326375490259901724318417282490381013669369907172634591456093562804817619088541139197295566119025340753504551181849637311135721749781508599986604297367184024832063244170708516276138881274050123154061261400555714340883186862513180076034227381325986778900033035271138655856774900640513222370028851174708127168138320353170733101698853656169993319673416613148847856645369672692529378995443207444594273057554487979004598416150084227401916344689412618619438448163532829476050395847632527872171466077596420579111935655948011958295269845348728093773223079073844056249320021673835889337508365974745082494429520405364807731177301033105317504598755797615253639402875556822548885403324468968688081324415138942761411383136692419857017732401643583734850202954820532128654998429582364071761679549481910843257745265279637667887140300466774352050912844380241050651258180275200815352369240882167289004295794564109889889269179996212714714458575936226321104624072454841164775916142627332806064018224525164016695314314347796858979595575200364428181967192955575666279039378843286408754555392949806946645272779989367162590990155090123485498591643202931850375304596375905040894907883795495531973063133667828743239015794167738995644803634956668179284039898597512529169275586457665799164516562292975683985060091796832342494491373174330112665519247229303875479486974991583590476620534003745244017631773164770668619405761082962617937101857356409941279592544350375405219575974126592846112255164629949430574555403773309856109694461333796592284237029627367211514853180524299118138478451153905888045881614498631963589913135985414863788962876846147846628347006439891634285580164416759808335403865010894803406001084256968426319377496467514711501242859049215217175932105142036932922159593840688740146318156888436414331862371565272206587245298089296731351244213074890170670033377489445543676549107903700397006906492825094641134321103020566819415104617467122359018817688233450500501674316336045773967309099840915333362913551331606095797883799203325457917100240813210716381522767690827168889998410123012522625192386266891958217820981603489696763988131089633814064095572625729332283447625338869498322983087785914436221597022313002927347008756628110001922932560247740367808474530340774851179602199486904005808229704948519138198178490398639395450816804233987070355896599389335828480537213524997778714347640399984308995088420509002845080144620405829464553476668492797708749149504677116251041161527477565527029101636258115920017204791021851941390155387061436656507482038727120866216704130714167394668768083810793765483138980317815833658063058284746389040573120007172315758558630757121284085429006984919093043702411849336918868484663446425142747565920254)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1017764174842636208772987619922385052677897887310038115,3367348039703904180576147096676,139218914900984137109972661944012234055839254496406,30831134517650892284029459653903516,1677081655106550756193627217530767482340518,69061528209048561643204373415355341339607788471474,81121771359405270593760243392615278608631078896823,1677081655106392281731021973763806825596089,2535567187750768374711600235711,2535567187751218787452505572548,279557723371373067115336378225193578691366121951514752146848691428358726927560,28382946914439100622047229484803185995178242371434061240971308825853084892,78928225460211330140692111434107177281543188792547,146294192876287140845896932,2069042413067261245359658082467422265033961,15741031743757899559373601225589995,769309988340263227443853780617933297077386510670120175,12692512971774623499508,225978901637155905775742279749244437750,42387797389113313878658107263132713264729470723751638541452582,3763492480381300689674702341416,2297889959076888518377915172138,280494994891047207565018437,5811917572068673220979100523137140987238657737643600922005,390022547061711882983055036340502335862324183915861066265668109725,5811917572068673220979100523137126478800440616004302947779,709446880383159635973005835044117508364745172132185547,178938879895153008301589966,390022547625804944609957468088036918401940330977758019205909464550,267186774765672669846881767,159525210154052986288131358978295776746,26505901107154664616945221635288183003108880310728352228854650699772610034,709446880383159635973005914302504496339082594409563647]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 82630721019015077318836209496155378280958472290335554535289898307647445084740047704341496642045402849580441303693784863442805354156573305321189864687168763494126863564346009514452382533729873928635558443263295265397716153899997473292931422950170501746448453888840469044332542015072435648454032391143556544596553662262432786600788056235335103598694260141409846802570375740701313836975500225550169372233364291725058084838069021590393521803915418518743066414986123940777388754447508448249550940619934716575204131876959123161933303379719527461217440915835308311755239834558439574052047962080360636447655344936958892542561106446228791521899878610948145156841037284993994942291667249106057854431805464474298404775346328083097414256561672353431841427318298528836762528613907477530907153702979702876576601991242567266813151487866262261432135039831250893987975097938978672872227163199933946996700630359104024732943348926843300201754646627550024570666544050627113234785846285963103917566619720582194686470820880093615490619290297984338234006390378165903929699679300052184203078380746995895715247040848102885404692776183110823453460767416045056801408408033624297535296723172388666374041176180156051316579911891527191422431482813080714472287115846451380098430644256103833184019837915853163184660319548541729943336604587079373703492346059910320534789592712014839198064673204625129581687988277054760538832660170302814504044609609758935313590055070941789838139978688137739085837142219356028921552977897338508841325515149900360237850398119444366529030926957964873541219284862628569332321828544034808589080166853771410222436594690755036172315167257544611877466275341820329353856189977910429283438300306329330457990185376867341152460210719592001603451513621099178796717313870049309206567399748705308296371214978636705087206870049362220523420705965431473132358219488343325407401228277880373131363574575960184643856553480534533224143064864649673564787487504540250699245150184112352082184342833950108272351949261668834295615525553662895329913297174600018204735644471462796679925291849240140378431020799608959425438407839755402735403085060685513902395539511759023004555818309377924603648256503919906551391295836356812908437135185213256879371791099804798010825045288967040904482021304556892975220876750705757560465777556530056842652996428401892639333003275995307111032708616034518436812971751594056013735645661090558001941827887035666025051271474190692181145539945035302727291664186661732422927371721998605286814543135225330704786424588503858531099350237517325087265054685740894858447212610871444417533892155880199903620978420101949685113116691550071969008565749885644167550796523008837660766945891470999383882787280894858246276539443167540568345201872333277537687970850500561898351216328086865213003703456144352185955279136959232163862570207658025532924988579024487979037)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [37781093810695121946123,1676994590348149829384793412193865274672676,297413462301160506066224711,54081136426394177686314142427327552068880545105590,2545513023125555517072731817656,47410361494854197241709152543512123871545846678657712974874313,125622188004919612645411640878794688204,84775525539876719268627463763922670652305750378248,83086567383553277967349205425577412363,302257726130004669184689935,1203321533971491864408358746892443079821075,5395006925838729018432388209336151961474222332335964702553,287123632921345234632557280014118963067,2297877871588534866887223560064,381795025256088593560414729030788629350063650246428780403490605055]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2061708416613317368885887679108277323922977709454241977694863159420325061588150252704544589688460533645409485777016017760460644708486027873510971373305442771829235280131893680902340016852297703199040730411123148380212889043692174020804414496284117955135888698577436288485594866568100665660581688987744143818651753507688545935117680722728866605149194110965489857222207828744991166566372109652548304294048436504226333123194752311900317887896069172894674651185979553722371238208870052871047464223325341257220022328246611929392336238121681243656316408221507600379441728901123551696077161062751199126379611711689163725742818212313544059037205869757968482430316233093232395397435351425876580383695050810514964165696122440004494037475756611029013327743729518872165959032913026282256335288347100465617285475519504247910354092395073589942603585128916118767490539008991855788809696186640675012182860852401478280230152237169417921186616165482869063214738551276872054301465359200938909840674603173155430630662345091711573615470180293311898558833779700519413180271499459580868478872223103041053611961287088353137538528536577043477814282395007079670517444057872149269532403026112193320705448976164381173930455355283077554057797893985159300306091481518179560024022587874696938526798270555344274068224671192044526556081160271187007180428619639585696004520781320976821284022009527578993356203733069053896849325128730077213518254746644501248627471687415816621936666859578973023019075440198632027719984711609160589911178056043433352311970585322947660402096184965276043780021183641290989549903707755062219103946184087198471719216604530960468065239758292336609366889723525970845976654533179841915790302402189225724466440261950512489082187687220953363092359253499693186033105421416044063967341942440384708657292011020386845048047455377321714167623046340276108849855014003435821462609891191540556856501994756347196141619335387965439689057771190216361665566910057232794606476857073525063830947702294346896064664752807985396709842522602574732213347027191310138813075806443373286825971421035964588559046702333528298647821108193839406284793100231582939308088480545420015972610195954949110859419994812405074883382520002161423711097570775064923699836779981579099161803341458816089543561919023902136781718907254162606525223909061005460447189041428616540735943346848383933004508139036017147665845372120664467798856050534052042850297048032941216573736970806052628619479502006070532778291533121831285360586732406079610177920759621216595380668259029264825248837530949376969977873478468272513011217776522515221961595196129549045587139928708830666556102570203292065281707505170864914998978898411401257433642033483340446247912289273205060117095038422854177110125614931512419375441571734712193069139412786359285363930948660264578945213796386290553183453490242322702323020752056030804)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [84775525452762437872033165308282831326918784894979,4149729768505872310988493047812,11463612144295323096006902312218967061536852108,1399366716832925182618030067409541877647501,308303240815899745367836870,17119809677729163279690158101514449,17858051731749663426770,222464489568410273690962131,37488053876026750945493,3763488852275532119915599120599,227307561507590845710134398622168697080,128627399646056407964234810126235696050975338187005,15165791779469793470316380104604802912353962244,309512166599507567756429617,84775525452763768722869324659362319246242948073837,694481104509029891049399561175848135711106632193952167,146889835689879377979535979845268949419,696981374102832854189254092314735495236015,583712067512709129076918860597435524807749352117389754,46605837993066639997889797485814896803796342658770309326064072,5689189214349488739497227365819906214682947644597174815231]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 38312059517534855016149011632233711937335554065638753555322141487321227666789138819302909483265345958217172234427923812374684680854733128203003581315215117106415648210564232484199480025368465127920859911831269869911413001034654352161159034662401533302119675346161229313219658679735213922768250815794369406560135579963517489262148188590586104237621429120061876726959378775696501498953574362024171179411823900935867142004852064742655039473891226540700793192015950932251924357294667744304514347572612269795584384340758098867554113906289036803055634072724275917510309101286528530874707209190413407611422445850230754956046819067867898696547429907847823123420875625641257315977386190672767592404311434790035495484158067395157149492304719794411495544345218414169899125902589234679476611998676065371123903926435928791007875897334434019769626335183047402360900502374454261436239141804963703483557817062680298677046003053489420983588716036599854437142123279705194694693959305924670434092829961564593106230487951663945389538109604427179080297944151572694845771692711561825376740062639144275089884595640841899226210106526125609581927820421219010751436678052316660487542848347356838367688858247725818674744421298154849804303786868342098939173818631370280411054746616366000152586736611217090696565050470334405950467572771427731050152637757371571598462116857477889134703901463458948929951331317096950071156896985980806746068503408938925841506950607514862081893202032999485726896033998432121169059843143768699417550666993921319180671207326047277697392970837110981055183326614563660958451814782163245563795875417289662931789550451583142629924724201818683945748392137227576649883204213387279584566801102212279685064637665439034261219152341006980359212093191884272830852642822510128537481603815449822072269026778871815220971508764181218107869468675170487328890403076617578604663496658444642740685864453177943062847078690545036084311040423947614118104379781504348280227962865881382116826136339125992745988876264179245935120437597503728490663762634058870730805763845619970694917354520405800917758913822814034319063272145950041437720645519774718348111875796886654612634338394913696791640900290695660520433871139403840026925534310847442804830606009919337047949447179134308101855086845399527103280600928756771746769410924030689707246744565622193089580762648545751913702233330314093482711886864968054907051986669997593734832907831536111620970665829801969822561724103286208828539180505828564904936326738807342211447734739877835011785973020564773323284617000661090675189432046013195354085042445831214812228644632726286897984818958586139443561536985725724562538391934250288587708943082840893272121383097283976817168597695387012170115754967859872852658061204964267546507089682259600066465938872414300507275198870919611072573119798546493676711757015212426524)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [10348574884370414779300923499546244058461784581,33502061785120227576437,310731569881512516753312375,10348574884368792137015029794497117282393934673,17850600426241256615541203536857938,308302354759630884433480535,2436488465935303510184976665432,274453317362273776071035745,28272734691963531849063737635178674494348706818423026938545468712696957823,1203321535999703103329299030516326814501762,10142403245062212757591757280660355,80753541280467878317487826763053586158372106193800,6277796230378711534882350910781259221410321195669078166453,5689302965581378746440262685017419887700874204839968787411,2248278054059518835333668719572,15902875011071316275807028616383447,1236035833009048134246693912981431827221467,3451274723114038162034319148272125017610817352941891337777271834692590,2535567187750786389109841251313,1393962746258237425413331278025568899451892,28042366006442390670326,20770821689094342715792078175751166,170161468068920371021982771217641131007]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 41305597184150966468082153765361825365895844292616526959133001609299155782685537611692582346293744228318105100997478856503553987038380115027235819136511038573228294604874963814632099128431665830903707331733245600270479304756302072375844609880853572208630983650016428445436445186244798336122894754425325317830043083130804505279958090804385346564309838084037161978881685550566552371762483914821217775797660880568004242294320443687197951865669642744626094541529910993043403183038185235748063658203656719550526604558208173612009067554961547540771120616389255443499619208222015754447689993226814489996509324465299879941002381646771805656161666308003815579356783225576439950478821864946099864108439139973161414385028292469886364107521739475438790573015123525226484414753120327831118979430372498894414299127415773079684637050268110226385178850325658275994950305708705543940631206972454437667109795693743604439503703171115455249126486745141242149076520511101249602354460589960777210465975219808354706728879208849863934054269593415269886526556919045489877626940370474977903212447769337215298290530286793559469898476605734157089684965315664139457281688309313924925590311543004089696431205087075714288904522111231442808571939286050999702988728666683476404144944774185237150188166612414534717381027666146047875971760333857832186239265133385082199041947012713780599071819116201520143960596024992674195809306841219951252740887403163647154851465930164238201647980386274985807705019122788369554304894724179241890183820523292385863077503731170402655157549511550886953337592129068001177423574377415563926050298566694311127993791345755195792665073515164559735808033234457641933239666385603863384172485298930828987763543836860757693812098834825742279881510408631431617257234388660745689628830898882029592885660695102965257070885279071355729591742010514456993879450309545239561394943077847395212840639978489225697576615471968359656851180535125165107888499276022282229174969289287686716348748961347357278272115671012168415512838041732110818085578654636944261786612939682873040160789972527413722952520680613701326096029159675448261983631039006092052851336309751660153573339874851793920601102032329987617366466857964327277754742428523831478631388029013585577814842828959227188124287671544409343053422380557523369892255847540792798996550406364953557029794380104109223428893739834613741689197726972266384777945382942444122574304087952084568734609566212422201659555952432162653154613092893358059399090689455196209329490690099991858665024100747554576083807844320105941364201933232548121615223842334268265412679015197490849115754951874471742784245156531053885289420440455706641501611752712540598557038914351602920490493385040271762561573474228094942760737803209370274835449911540188997455859866097867783844468469112073418012949323611684257347715222349329581127441441)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [32765381086824289356810,3763624253295638646878329785355,296219589925484938096463084,296214867559002059860266222,28189219284110676774128,2297853680232361989286585978102,49218289493072091615511038696592419464698100258788948259032374,2535500694469524257298837687609,2476146073245118958431822564761,30911303466232076759022496683543962,93546453402201031692262744144454188666498946715130,24517658889576689262503143226133923634046666876985818690340470883179187711]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1942935303083348636487105755636153211809183133195638956814990625981051299084577093774897353787121832598557063553363362445981219567047524773313788131329969635630144990216258643639442501276410246374673823173608020787101189023971833018741161912445345537126111237549507182571008646139814904122529956418028960368937137583698049016611255726350930716270370340046001080950550067247043910157413962376977576984655162889452138007878431811335707858568565644950166265133837553451469229613398607735584993497462473288034566288797887162195557683560372971050552316080858881060773398999182772927825223004627279423684423015782736737474669234504690022828847602352722335316139787441158294888581758701785372937887741413423882880806679867169700431711766476347342290862820642683942898366177129753988622250379665879219628822203779497796381262731462134388341000724654605698451806967977334303320058520601714877343496970390432496322488159837440388725189415860993667774646242656282971878208736496784317388447953494847256045453915162611836681586258983449671161294888841272831978428602512468954305569416527538269341778034559334962877621206093816970278376588343513634260049096590612124839143893151795061965653247044825185276143344616524004869669466221439064214159595873336032899069310219352545116280305624929590356245340107579722970546581600213312794237918093009762197162368737380280849602262451999747057929606245698219712608920434604790707482488324804813773059400792303669978428276175742171482925614948850698033698605597260575591951048229202752147173762474955655703650534558903404463002439380116469989604745851629756703180193587049309073211252199581476311480737116438583024199538345735615870038980578700476639367433009299802211910303604391255941973935748716546338969414718701269089207148344131819740469655409309938870343529090625142064506605165381006510408171043856591150492805398161043975961156621999475506652395641184979613800584821146184337260237408532729762380039173067865992864716945792307653711917038951972282397338642865477190377423356593601438923464605942274727787195338824824754059931623725407646174372543171708345396680203415096375065522729526189772221092979253525403254460722026033077896443720369049736278006359893087039513978685558932261073918741352144449938646367855878781801572207564607195296906457169723244935659009167281997596494310293544387971070905115000076973592036289286406085602872125947346558421374506734646606061096793754680315277524927297240404966724562378619545496595352695842274207435975058828010009900415221555463275497936689773984908448219992217921603252577849862890238921635858219386603683020881039224733704228665307853444748080471931817617735167863375912719332399115028655633103470812077951159002315247993222248484244277351296410239146331556349456443975944591801160983238839737970278577059799157441892)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [6130571873534813708109696640480335398265665579066384600619,11419244795417743598263519992936410570040823478,37043836647272461487800,1034580698857826485978813401883731267702477,10348574884368791938926488292962131794578821024,4278475536723874718267395198882,10348574884368791938926488292962131794579083180,10348574884368791938926488292998178185126629308,84776729954369261203100106005171765800995160084461,401549718731748388285757067648191545933789299722544129293553389550,85080409288095339662013562504493027312,84775837886433079533082025220131606245923376877567]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 37893524989718900160525734556702876361652114971041657513317614612801691250521429346112235075015500383136453544704109111599610032553448998384963635622445266600183701626723433312270066575776077427677559924652674082686462124125205455511934973509686611260538622324366715048767649104715941882602677202588564820593004439452181331958076895269483052272610467928739344023350902032495524129721955594028178165164559137787465491454206543008403329849172191166044463313850367842454609795217668853689998176743811428222702953228253183883703254557961783729096208764933873469595930637018679220121908885320098343584033084617963473804296002623650813527646348497592299535354723310810863859356919508886434921087749377552087147119006572272846535321069960250873607326783332209821408806204688395277659958820637263863364923777318206389361804694962636549194552510387311836130581520721302907805528500792538534028139583502805267537145035213007982785046489049029952862679309711834623949583959021442647188956020880015373622230719875638162613524404194933477868373247915797445751702904803500365454522305157107221359394971294688869621258018250666708782324755759263504922214516350633064284395127685209978321770726975770931710183211454898218824777153933821294448620045582113873957921599700517300611233650505121114011078049218430642637643252122198900529563323774174372219955567047496824988458897619900927296448062806867667006364023404227947998650203103286077666803578096277189984893217053584323740756290256549649169500985489974768492347464267325946197677242452414499557167664908464924790821545121196243305866342115538860419482977125688266594633793749934688545925217336523807949178229920620320054549933221651515611524276401101547975639716308877143027151477672061055156341636616703280228755592013807868768298123953278808414482433419511474043024507212872198436746150810621457062044272731144009626075568685930922444616718998828740273924135770575623103639643887029039411217578767538472860820278591426737870477146184009496611353757867949331995882099003383496174811004873132673641824010597568036192760018968313462207459823282843782293723571380796011694121176371368329178048276834536625241592484017567692234618002187698187390594766283412435878202352304783384845421814887288727739410047350729632631815695449688620558456128008082547016121930235985439842359208556010261282594893621032003568577922734432290883423348781807150238901790814435683400790376293768455331438940611607297526556828309456462259665550065902396863749107399874180840020490491170239981018862951304611846001450864147289886493210908285680095363044107810423359040256063696703299240241803713443800891780613234172600047439790025440029013990831908763962583060098774984682539342605866637615039593264805113641810666581253782406374145638748905721330278453022051592668484129902537720769562128)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [3495186971437453387,696981374021653698173076445776710159978660,83086567294417965409935994138600820903,280497208842688798893166764,154205782478582738919950847220689162460,3723878398533872666537954627806,122301957820256128459728185843692359928,3367343199425580946204849393925,215210638637941476102525192,302257726129804556725244169,2069042413067261253822138819769828367585599,993831348713937210406856306871123574883553318611079491,411052636774753270960902470,262351219079192142892781895,10348618467762797961955655682052450872932454766,5575845164728878472368030186558114099866554738,4215815705823990131,3109834742603074130724181070198,3733767402735228284338795336061,9679182281257539564838852756316221834075394434,4100204916478988746560422629763,206039913505679740117301949739347792261,3060330444233711567628704895367,9817835181057098257368820416795016,27747505077725803496247985787163018,2792506679895150988,3733767402735228284338795860365,4143678938357748110,2416681425306701300229326786959,21843124945411532181909,295002104780443966178611607,667542706329637795443738216982918173339638422576189929,44798032633404494918603527912768981540280388324284289761563123,44798694767260216591456701630580165373846187539703248185872895]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 189848575428083615512741630030838366101623231985240289849190270450588317597203559039291029119207279906570480524114453368697171193739091079392283908650580752748287540108426025037826600841490777880275564763757557816576207032633207475902464614166011689489278241444554041872627613152952110138174462150240516182515503399558327408829734898187638152437355537125647184665103239535219973720107900084336573921402250289591166551881618828914937936601394852851074423792732544123596558843835877330345271028773657664228205181103057513941946853841193949295202917551265370063749671656581316062313522143305319877299832816190487958465093359999159346826832117318182021769526759786807254204382559990368902795947447017857989625962725655848045890285103165296764743837637008376450983347046827322940015569596414574802430934086421250105321554237715294192311003581388674604617819197367724157573898817544752799099085875920370249926000981938017010220899475766248675241100927629445177003273548437876164762255536003231859689058198880011474957735186835808621642977868471277853937654964171961700762094425199320412004405401817813989620663407903863517911249064943100529039524751109659626962366964395000009721404927807428819452717818548607964683365188738429921726593439926284800031607809257267577713082687557289567921610292117947132870821924201940324454840961676558066799439216851093215757885429146191097472788922662024472647519691984386853752325747770078911663839190357692119167669563686712120258435431929166703567036253787382952289223171347622063747591953349806119635439812729769158889424787684297624650303417499752922087453420827646700324974352814888581339591912222022850788206394447088009358773867760888469685105718822154058895829777290735229705866567271394893406270589568406061315742769408700492655246358476721171480282667406519652433170593307339051785169010592063475701512700317246621805084444934580831453184553860558092645481033339837465309773933004807275871806421696712228204463985424815675844268461811351826025582685994689540394385042133680396716585689184043039664893099917884785116310453120252120385771901841360730370838417588937375641077796805621379101111321868379954202941794097007403169638445610609732429337942594201358143540158232228936239233798302494309796988498986403075527041980319330179224347254314851933663164824742398958131334714331847788536313255995239184735934201014019481099261698420151728849553918640328635184147329767083070998967394083207214329775329247915551291843213563065825085625248927861003545905123558058820367997682583038396423075093267094764996102076318381003465607608348488314118737219968151849537905779730167637143629581928439280358897800104471264144485554720268687864766297918460794266956093918291083586309156180202605621319954131115091162706246856606433881143649754338773374592450742792100370480149395282798402632099432249577788596426305184300852299792356408025650258889506825428746170)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [44798032633404494918701531893547240494906439472405071608304131,646580022970100217173386392006944722233871989952238085,168830617460545630035429670100763824739,168830617460545622508347387316708201060,20771069296448555833488975456817898,9947161470795240930374536171300980046083019688,664308283810711198603814854661667377959863,229723062540948864044323774,1822441188097977388658890396607,1822429098544128881234713269185,4659352205406980161462297717797795265151234582556210779081,81487146964772545036239846412975655031528328418282,921985390259697812701573537606019540160660800870700018,110914556704440078574363790992619934325957683358643269389043461036942691107411326893970431]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1003921637312129271964307504232338818480953635868214616376412556277247547254072845931470649681213337603828057171364237626147246844760728410001280406399308884563011369879799039186737260086699890245170692499546663668967129065786551334153946160360904296293795188893351295916348054927473120843707364595331455001810858471154012400076180455179809097272560647807805412933284551775520482070555921500316456024490611548082196385221358103196869921591306253936779882659926364657168147288137329892623102789589489055926099207057079653947252296231584320869710771870815276059449565597451209958020462169607766092150625623057576805583798116450229273636170686235104403410511110898177387566958009195757509977213466887534761697336541939110889659321876614307841072400094822397591844944220733748577679854789328622492068592826743337391804817081541055522530259087806115347113118047035015501241366063115045340233093520092714097389928167660965983653163013370896909277224805245964582940253030525563959924897740345172554758069129925321549690920613820975487766311994004909307004912156496349399129211055276603566021847445504253767742863821864103708512681169615235607441908197039419494746419044447806537369794684382846088400204314718172951783342304932882786974660053622582697818746897432111216487018381847846927395798450244808446708593385830928670995632287034645975638485602582559314133271013104029881345166821125685348265117244002479142515781436965452890710760562299534627404741167594944593598231434691335631651112443000436527864199644477039015372399184786443818952386266319842105918125638167615952810889712391436243652902855756215893382342178309596485971713687424103084070115323234861039376647680695262484160790610190541923123413443464965625964033769324503778413240396731921728748641955032538356920194083975204472850368467097349602980476421289052305954895109705638202961360706746406705387968417952714944056048001278658551850522180314026518657007213080103667145415858462269650011671472554313379828009308434464625929771153074727756866778322687737750100373381415670570828481116248297978176574838115947630709168105975021966310277947558720601304331745801603562333829938680669662625868419466001482208768401378318271407443268631431948084392923876092809010350614537826150647499120851333014471839180504932413451260631575623304095531746718529947204197017102086928692058693837580939510101464329016207657171958704795494151894096565483310218745772621860061217571295591121277802563770821794179124270080985357255459454246323872805241994269463769481541417326126914568965553026951885395232110529758755074746852482979983688144660224438416306510255188875819389700417739576243180714929636688273898805488450877715073966391900514530405090123824161434386888640833940225468672663914202746750625060469861028653054351021720959350469780601058963872529080891325455858794948)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [81487146768754612241264993454107340488956808320260,125624054026245036920961424348138460421,4143749315693368582,2297894797731898208273553446152,4278468282136083506145896518921,3387128480717757740765258503434,658563240805252521645266683706355010721073594285053199,2436561007092903023125591250192,27585225980556744479288755055547667,2436495720374529804071376508181,2079954477524385418892702143766,186106929581523758402573218820060304665,25962752021863400147132927416751386,28558900489821458297993273677763874,5709671416650001142851156340055648820511167892,5468605648764571228701601826159227515628178244677405693375,30830530399283615051713956195259841,5468605646205114577039008111310356285272210742094630671852,37548506404157857674497922028744781623107578707870944808964653286620583416,343799288485170524002636040800126153737479970764614017911864981087914046543359]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 58026398202052964893331230437399037918071644070712634223305003531187209578510545675910319583246639851502237595081659236264398236770509804500825320274512648957529134798184915228535707136030192351170986827845974582140419378169961981881652770458225397302580258054854674134986926456360107925189691583952054518210684832484851278275570813570763684982934302133441087393691864716554238172274633648891842144718179600733518816250510484309541170740789382020507066783261593682598671462801989773812914528278298662740384102774441533414323852586413110912089657160449547743264961432355261783495729246157395717104306128095157508416350522716434344744467825184827706729670618105098774874242524708161209449395195262938560309343362885712342165028534717145292510953349926131601983491626128942170258326085260967720515734509238239673788589664262348725453777553863628843298137027136625534988703522222562769954109966639191571619145239397091521988852792061194341851947102385776392814315232923741980376043780747185575790583625587589142459779076142231727901081507419233910496952488926009705005264320382098466619050851572266305776832380898660091066112236833373881292258774352643605478296592297094722352380096841801033770153438229659259367545684007593760364675531621480033725299357360541366605994455741955249228565665570808978378936750223422931420576895659752549609517505224495976691159178906843083373982146314629410545361360295024171891039143840812256984488485929263372968660878088716603969877591270255090805121411411341400586893354642937416178386676919388505369020450523715658372010796962666559030106390825422052011530151801860199783330231987863251013468442963318784657738549472074252869587903213594405774388778524030699762631205400566881609063857759237451790846564939340939075636241329995242480365824429275007975178071090037196208777215140676507019730088673471262669539057242790560005054507903976357784549780484879727844631947019238605788026177747505936671709448887804873147836907056109830035136956882599923255696866232291147420392720643841792433649285374110795330369944237090390570690109300321844474221371043483506939958923965309771936265695330425598037521813692642452176405348413159290206977687774220121773999022870471409782473824409161884049958980623290905489484271466675596790813645789444097175935899516378625596416872462970324296705822990022632659592559143475088657797279332333908776184808194115626086009225921110208466790758885937643294075585626849459903554745238000912521512077332290631764733900999304132667953428481319441503301189111801691274959550561301510136535549893716713362842511814291084181398655242703179689454256548826581979912187126835792169211553503220324371721232289523028100383595306286105573290546811088195501776821904057638556151682430105942598726432640321934911144062026955221280937708746021719739837416347165366020357183951198525149205688474901939652)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [4017630907097404950,3367337155829680722555200919150,83086648750887061778014614281056704189,46773628223406109969927927255431022826547619747593,81488574239687838808085248172381204033890757302125,1214212565908041917316432740661244827031411,667554400171724237965201840135128936832464030654191497,1029112250582999353339062136254027275884455,667554400171522775515834422358837194894354324365694945,1399404607620221025763011902310907373475812,1822392823242710389749368248294,696981371668507914212095915235015677466600,163514841322064001615516551476487968745,2139382853850445070999162214378,17525824338742846021662536985401324,5263607493407412923430784125288751944702842861,642530211597584584170513368671659418769391,620398609360921295223964041075921785158526622956482582304453842933,37782823236932497725432,9411969098237933552444262029514746,3763488852275514107713965414396,69061662035297823660786761897653620214615180728319]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 46051944804258721068169087893393061384658111209836670716390411934027076284694297666345662110962555451038910695653174921743016143265364213046494126199481118572395485066515570415766251955775238116086973013916509938607021977643367709005839867427386713525190729982429642013824283540183646169936874107384279269935332615057891280754860552363092865577226619990133046673255731275024685135595508122656549033242896049046676749067787245722624389390983001908339676424410634798024428066251237637046842352330628258628661645087173356597653342936295113449843137211225477351675862729360380104644984512192887612986570045948452688367250335039723365257906057162371112786986696838982094763719424532241675357475617941524876070653090342214412483415519115914659082665930028705875398261759078636423455113058173847527525272658451790949805859905714262618486656579501824441988293572927388646123546978664172558433625805265811119383259349320089646026694659781696385964482261291830056336917572612437232350786680465193674677564972482427495140307246748368022343328143876952255531619998858636056310625160374932599611685828778690680854458821804129443841628229134717843087876328726061486338151449893802440443319090368618208148389221229901140807964458184032849003718701456170591648876743655373592308576854820301026544596314424663371656022862092784206668166210571114626610459280671362473559256647672367003017795121278555839132509078170654571937377642525393444916437795402826025284979681471847009792882708539134114447547148762741656849570998604730822164132666779505214619181730435442958542397504349848942423925538850437740463197766657833212182119141159383078386698206799239173786947852447069099900025635359140722951886727754854444972324375407108061538157931490646335755314147342365081572934016972516736658083766128571971587281248553703408493071994401794098083689148500384087268564396587760448423251046591467355694983946693162849426931903104512759275289775065176472280691232088409822853534494346415662295889148251428791952040116926345206029738315173334694811279968607244211187941457572644346439503029408681529009292032368873355388959097263578527962938478048026973737988766009157139419890137574921738271948060033281629331060835606371288639887695601769406379925442811428205876807275702675808541928748824833460143285132508782108598014299878849004443957456977796349925516163744557856708670086241463798364721079202154228997995164847255213695472079776931984922814770492178123721469958273235664090409189783823875052077197000738019356253405173126231629677180799360110139531774475244919763250735720230328697353170955943236457175446964477597081377468497081883102677169233525648286158309699708731973771140926834241361797665730847833160757110837436899036509186179137597656592479999524261290485464354065962737362932525766853951370839239031584408094079808784491871617655533350356676805145565649864215978661000)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [20284846123549676965353822151661642,3773381488715303467131091966027,1214274380202410203338939669316723761666269,3367337155829698736966596679920,25962752021863400147130722219251967,2416674167323700242480461273439,898428533534938694949058846178911397402984,2436534409838815296192608754102,748369595646226922139961908642707126911909391823067575,3723874771756071542481411692987,2436561002369383574763356314044,25962752021863400147130726514743742,748369595646226922139962106725203409233153164351265272,1852873373268548663630094760320332901742693406565839451769083978121733245865056767]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1169042105907417169964538092504477630503310932576318101199853221735625921046310152159133329066098996765956987324924688377583716949395315317320829536635729510341108516093006493121054286625789328038219097952189247682950175319775481697282964324705463700181408118230750587225280230945456465117663136242637145940680492755323095307934951582566256849333290292240579131872432496261372239406059074185651641135602922919265767228343947945842338199096850184977493839474088575106026404165704568495516727044781253250258668114196870371821787848908202891501123779434231534880238860890918224754348133852107405833491824270786231192941476783551548734043579757423217676052007006090759405807392575684981378028377651998683008220005472834272127471257009121403285001471439747619661188633690386466969065742006661534981899549338779943587607585896696401538504794171867197155406283659188843567491306009866740946676679805936943330909011861320049612129119632526503401547909517506683283550242193020101102675683586064746982586611252932278460993997314134079553578692493279771240334289752628030100094433085744772134917315407852320421048121201571588554365603673140050865035825529376246640702584067674304077524993871526488148109381565894390124364250802451324314479310580700252145424672658714534726627942164399328626023273249825159645154134829385994939721790754209087544770007578873974819418763403688072948149569236492376877557703229457881048582722980337354954802814339554304526082041438402157357552783007438736194069499688099068777552935602008166466830867715705207330859962084406812294446726167707139071438407687598889420830057456947493953678761110273050214246749437463256295012116248712608617046805073189139706941753256251215689734787049239937641924644491281473514679531231570533217861025587124105481125512378180051870474369848473764949114986320595906297379240188454683867903765100452365977325764313221324831925359351167525386651364613166865340625774127954353533331893778590714707829429253941165911974969622991704104776417025239462901239452680102795773429591230091811963345767188599708011119169430063991073962645041237452224862635280952362494341230292633621617233087398774756118275642705822496063489264364661485279843225291868234978844259593060649919919085849528636311894601920050641660478439916758232739503669339371806492735523053301238820442060218188991019900631669533284264272696989631577480208275091650542302327785887785863452497414140049065807749988786762048267733155794524951434272257382494552763437536344808336909895257808947728714132116659531796800855151559212960854372352862155078240668653508428153946670476485336868254841865495840717098172373011594853203276389995753396712107728543156220161987439569731329419171176928727287265482896212235272074885135064670472582992673560907824620720125231586664223154492150817528926244204515526364897458421256689604)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [30830500685095894653653886359230997,1203364073486464627663421441431823717390959,14273446134325209806591598352106033727365208696,741078890732154,135411646656250855805180539,16771162278956257936600133271611573129131612799,3289485403136406711949647032196321510019150327127071916461004688120475,413066240930550617815751721266074200999795650754375467631064832700,9679656002170992542707613897304997949724187327,27586226269962689786492989234666177,37487999839433660848835,37487999839428292139717,6277766274340744426680323934445129640726906422510880742101,751362750062822110330468805880144901507738019632176019,22717259502745167768594296716549013,22717170371062339221214503979604886,22718745070691584386488228943387544,261149819531122197645777817,1017776597874086230604836552095488412304314289053129630,22286135002772265524147,5419470006100563231365503092704356783740558785452529081325,1361292981551252815886559294292193940495344,960756330393123832502335265777,20284846084862132276231651339164660,14273506026017577105693170808494736321444502518,1251228828218381393876699873162030432670832592145013757,10299327913393476344005714261611102816350327514393197075455]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2116296496634000329979954138524287115479048450732241421048545449052204470803529436578439205588126278688624486259572872427455845838691508413831974399132574373497055933949293608612360757717679284962657945014342186806712497037736066971497089090124708458998649554530438950001604610818940674692200512827011854841461978569240211038812745187825355272500059393051361540432526756439994893592255294113209219605909759679225819256003452349208431020485988608715380790993764308558063941018098562776717397099363429977076852764615889501532763632326191399651335800508391595260405959322773194324261053980459909031311263667278390767918235701665008968968877784942006934109937682351240618696666916674223321049033859985218420899577909699678025821988425300277653751918137927383817884267983801198513470269325658772963946487239115579721070733881511366430413651975738199360536038045390348517400107326422462874471825494191363052125487636735516815826912955408130791759355807580539493646192481466130155863398981526168785308238490242195358014185596406011520892404020656368137739296350384036968882006195549027029305522386358408333040902296208514001531612716391046863633086161579775277133390500312895147485031372470789635128262489802532753354271977668710637361163986845793697318276869345386674528029537643594602132170284378698474197983769272312793220887861929519805226845410783505998236458315607095695608254582290037415203066492318859636021874415817453526889852312235115742767806145583342900516543873308426178272545786111007247371386416464164052448382419898665610587736452884211504621762939605528905868613548287711260346043110936393010757243891650971260485378036877109904692305786730346884025875979857664176463263606502622064699354175728125320635252554539745218605842602558707067824402233853656669088651300515334671356285115704418690681103565498828348129699386410679139428680724626061119091337254905593357296557986578370112794839020652202659430505028162734015649157385100978854421180289641587507178563768656320285355438836139526552170863041122345043886314346943252676040988340280138798536378790099802807748858976504600947063179246472896845774221676619792104345786761752384522607352063062319516707007194669632000556931204846326145871153450813268069168933079647295114062008850104214729591287784339358598328675025863058513082847913904716173431852538305245759148945452890050383536555851159454955256162830654936258553522555682460240070499091888174175611453091002346081202564622185333907135159655079685983059694411148203502997620439995727333087014507577678144994563005202803676452522891515914699329158338903078905723984636914268239789241327212569090374692145032438238709986729124111654753741480053658274289812636351773016175291421268683980181146935559792968047415303577696967181108070538383090344739660426152812610191021875671922257147462307380385979385437)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [3370398165483354486352646976142213490745822199384910418352245157321740,3370304370719103741449913479085145646686842968485008068818602296269861,3723878398533872701730916654118,3801394362704550952,1393962748367944823681603060658188881910907,3367337155829680722567013489793,309521021180690184077532291,3723878398533872659940615445719,2238449494673260472841789660376,27666078314353346804657633293393114,459429740211411966121368827,17525824338743288797556900444790014,1594617904185199455257750330627,3763492480380868275941022293252,2535591376155047845165344513321,2139413080537926478279543119174,6866346360006567630420237916703240859034812263650397314380,2254115479218380344058934179859904699456976,85080734113695608074202036423965171154,1029112250583009252023673140861905468317140,680645161547690053823503300002206146256343,1251232484648248329686005137254827714186092818102935006,22717170354137377494408116400971231,14273816440632000892361347652836554350779194848,253228318989209750445090714130515287521,85080734143412213646149192186953719266,268413411711419864377482724,2436561008569110857401629302246,2198842668740582103307725364719,1203364076407359421781111812486997667667440,10142403234181880543196274068446705,24406300724550508641009373537646227960565197400755105653390161455017287167]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 749132881906866143239418997739203055485227138877230237359071447099420096272710774330095980577264241034357975571806124257815165620495489570724790162613052120476507208743686525033023837748529216662719940200477050094533874140683312130327038954555695271564943218986516595277630091185050823850676195259353667729496863028293554383690740282851590062329737654613524702384062019325334487742023293627761628926384489735446759984118043641666648392384262425935311427915114515997725519071109685328967503844365448689328569235021274344965008318396844401991346796477064602078284800155895188226728045459707070247238595568084989289137278374039275827325565123134013349744951739195456401543540506562568661713025419774262762407415197933884018536292004112469838951942675815890767796302829263804429100899455740212050901755805189856278628013578878991427919283141990800625035427551081011492151240177344114943282301387596940684209014312539766665772315974710756346211699064445041829565277135782526930232042102034458578269188065508806395189201529496116153424201024400773039696749841179778801881207963705551329642429298675025929384453143520363411770010343456382680617971297629113590124309710229361902713941319206836064964101876754560845552745351119962648703297970331489623590813459803164894106893839668937544917144278567616031474640907261197581947547147633120357080602967629924870125779262354477509922918107382408946501701463504353277342046436893332023184165329325656374807223029503946092908748137681143910729070191727088043251082905377680827654618284181496539871217558585843508241401568016958165361330416922434765215052075555498281413698686526797977590220117524100015123922314895766462958096626253052922610845601485657713248288239510159951641332604990014955135162503466315802184710699472694905444350649930262829715946886366402482405932976455783222681363685182960949525502848137869509252980220928484737791913886416643453724183654172011484503258293198203643281006166905621677003728673626914742088793642688920661207928249534366934242265860337392977058227681266327746609735900971666218744414085680485442121146762430835809715431819265375459864388702796614886269674111034010604656579616119330280867588058773161842369730172029920410445205226308960981051680475800140858185954731956609086376155850590128292447517388266015739375744154464095848412234662918233365106732490804674956107962206548436366215103166292513653984785553460500616858963696106382480793732380117825031958314465338383282004150769812312406543822580259905368706431969164248583524247138226333056703681356433778839225900468940743051065267686575931574153353420745823151056033632045345733706043049752424330235332334117612476646696978479466548067613475738314533260403090909825776020755553507562368085878055613791173720138979988812284937623822016810069639786043382677646185155345810162538038781652757388789671371949725376002406907509150755552723296096038629088381233080149282869752490713663144608014638217469656934384348)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3763492480380868275941022293541,14274164812679692732877399520326077759037431337,33588908374264018509803750270066308,146895028501765701619070000174783192860,526624538262970312371734219824587573749346666335404247023646105391,170160007675924376237526774384375390007,2535567196015630295673858187066,3723878398533872664338930392892,269611267430957639739006782,17858051731750469164864,14273266467229236316095108968782006500115373896,32765309020433084538698,2198842668593530680430647598923,77102607424233405043530158573735272268,170160088805573673390932903010220400463,3109815400527848093798171074388,279293744052100872827854678,37781093810703712935767,631635857564660128097971184018697040617305,413466503827186209398775644,1125495474351596178918148525496665739692912977644412766,85080409585208205597351928005153939298,2476146056419796701823043002212,261157199273657172350492518,297427631166020182354911079,1465866090304901074743108329323,28189525564073735642988,105504235373,23041728526713207425733950033256302,290168319765250312208408434,222465965307826231103479668,222465965307936169381322613,2535562346143667053300809359225,302264220284761692970016637,3169281252668854065075506700159,372361697398332771928039304,20609364718319846384900139555512202,2139382853850444910465632722830,143571552864062977737898157178526293904,2278039395347136185531752570771,297422907826676220648251284,229719520333741154026643352,10223443762676832205735637024923547,18417893815227030223064805327691676,7870476252963464964454809647112097,411049094909814719541862308,15165508590763737024715908642845736852534353841,658865096222756303902982649870326611206066,164426604124689724598935476,222465965343991354678894517,24015403004544226422823440701743030,25151049593384300097446884882046903,42387651298888115201755686329662475832165038612410,631628548027845799785976246170498867290046,85077650652576841964038427477195677633,15166020388071982312211377923124826670839259076,79098477698488855743814094301329776583,297422908439368082527051720,222468621566915249094483916,20040209228123913803565399005618126,59179425048991498461136,9574198631861074344024187029118931,261149819278920614754934742,75533689641223338574452301962986013579072292166702756797112284,8430487556774307872066961517408347927215398877,2139353837858517616410416144350,11775822577074751819984769687384863284438294495,17710423707376619380704,17858051731752616779745,265994378291641585813446626,454574557099129827499991011,215213000686023576182874084,1485706985874363102371611697125,145085266750359563798863852,261148048643691121528823789,302263924686373405579436014,297431761831569602573524975,3404842278262300656,222464489568375107572490225,8742921240710277268329103317444959264128294898,261155132805984146063384563,309517478973484664760229876,222464193483615637577949173,413467832118864712154013686,413470488504063318486114295,194655505881982355378167800,297422907394423020229255161,10348776358781049277402702687870299213382574074,454574999820961199659212795,418302649899564488285151228,215201488548504149936594941,295012731618549972842340350,2545458626037546579953897398271]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 560137228055332393163754196046718032706894860098926840246030984294158090266595129067042574767846535399247421175540847939536027829119979170935904851060661839702303777125147786106908812179334580433370118259558159672003740273140593867166598214124144732537684528139352617027456150616677957915602478254181749024023525202999930019293081856000618301495354084342510654306797983621810683702435522771223711759931538204938364804273270818626819432579189457999483253779338439298015682486805315738291853231620851224029678058195988707555977750675389747365317668264728731851861694055636372766533850348035738820025787536939475825782797523917744861946951037090339372364472010737713506545382975934677771630088530613464997594425454602410741855273291634665933474769075968385771310401117502094521919282240100195148661170683853960154133464204954504414101655931390974263874663961302019558136738171712728227533909908252651163740403976315599110083126141036149734449364444100551223476086256607943913302316378369462165454844988852493934845595991265038975298083070649256133682020124571576351384855186185878559687358192070759067277628116281859110556946089304377366456650897886607339887053200396451686924991601490441938809841598928147750098310712771036846068931305253957723726257412994081857819510234005089166517610013699071742045360007179544420913328435549713176942385263908447057819964150049300043618203038970932701096842988823600224288429007723545032393680736463640792381372490651826540287240826718265299825448686505846404890932649421172955184683419380990905311620252769349085023388518964525080857276610523076219066684459544353810604860731786985186529260518422046237174327020963058234593699282260889879107606896590744696441017404445672129534671465243226428944976483476812717233879407439849049961025318876183954198948039315913388225216618865748459326679267302175385390985276821763516988517684269322779637160146490526051891336422023684485914838477330628644433336050748336776095688884682571307377680705963782949652336061379875018888036808379590861454060668146355424951410125687888624450692150977924692963764014704911581874678791871319842352211687346712218006043704534294486152660593480364678955197320887973428064306242270439195096000708427405189707917289614641603957151023579744806520179616519178332347893405944187510158456163664450879355278825727089078334430987958123282436406236783525083789920952613360951405576626433990522435010806236340221249208347931050375111875223692215888792750220612318080767473825635930507566709285562896848861422003881058060977937906540262560387524576482312669880607309799131503491949487467690944673817112664890021503447230435215199863655940148103616748070583244882593415749200102279369048246127551051277582029970683621736980896302878830849333679889026516379476551470034484730927669073655464832310970591617073009235470375998200198646451157134657598752400992709929390419715496788912790548297304538511672919393479072543279330838611101573578289235002252712678909272688021102374662068581804241537753305284556469185230392003406947546396211122510871925175099539966430325154541679079352480995406899014659872795159145463428647031676864984700442603644769495101045643435106176443880556)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3763492480381408751883483242496,2139353837859400339530373062657,3050507925786769816690507931650,2773090875319447709643302395907,1267801731895307613629821116420,3050424500902070359214671945733,3169277630613869768457377865734,3486193907448908468233561759751,3367343200311222857509907357704,2198842660623564359710756724745,3763492480380958365525486788618,252568653938874664773210305145536438283,459426788732322787318718476,3763488852275243858746142023693,17525824324226437712145771139883022,25070326071842998660240619355136015,10385811996361914633713874610315280,20771663582630405488743481802121233,14929319365818712938635234024120338,22718131052432099414376613625421843,9655338201605126082661581664706580,10385831800984691560569015720632341,85080409585204578377117209548598960150,85080734143412217483360249268320100375,18466307500740907956745978913463270190371987480,85080733846253407496521657868344123417,170161468306592782294672906401535385626,15701123943944823755382460077265789145882058779,1742451759360314054306323183633554145075228,14168720933606359195678,411048357040051771159666722,105189091083351336613109823,862025169788992,870821262811201,4100175892222956021918788083778,4001150368161573020885450842179,60212442717119233351748,57851259475684410744901,4139818997736120915357194608710,4238854200878951337349124546631,114094956616,114095874121,4209138802166554228795532075083,112484802636,115170205773,116242899022,57408537617915381506128,105503973457,881816379088979,59178344013533490077781,108727230550,193446579557942577705803863,379616137759744881664647256,372361697308260779380498522,2178957038784624359814126657627,374779844185476006260039773,1267801729386442289227089207391,3367348036014483301639907860577,252568653938874663740192637015921942626,10142413148582527202745949799374948,137389584271435079136141339610196337453906269102181,33588938105377438162141992201117799,83086567591538085342769798805047402601,83750451303830476575776355131068670061,10385455401926031656809066318848111,506558810136498435677642864,146232605033848810793086157354756366454,3377206820907235230660681818231,15335036857138386990659178031112317,252563705030902358955804417944690942080,2139353837858391500227418546306,3486308759976618446889656803459,85080734083962077393206283680437264516,4522141853204439174,20771366469763586093784319767896202,766326699952043872642561186246760973265782468256751755,1238045228376859986989585719450,22717170354138705659981423488688391,10142066510862646573453552516915470,10080965952622114656821246413803860954487120157,2548019408120259052807913868829545116038859851762386261238450303590690,69062554065108423585112709397507269147827226730916,565760442901368206008513128821936053600754702411555251,4634709548248008343621739551269676397695679542791171236297,7872216826177711106073010689349513804405318082000936311152822863599530864928973566083265241614586061712548351]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 2291653488518138380268554543288430399368197167830895640689181626634344033287002148051607748480946604842602866009736529546209460452269444236840476155563620881258492464906434309855816360392034725299907937778011612970170061122342152106328178847002169671662583684457699207854195211576021802758935322825965555695134288014667854221027442435732106434425781235062584266734184063218967004728268990235406151366191705248385072728992642177699875254086525999672832110552756295284403079293315326122929197787900353914124176658796530085809304085358543706828436068509789290916625891661197484405981427214806871962687310172585425337223002058221057480749146820751545755180201067292239359138220414795731495123958694758998891674151286282238238231024614671306114150372840378251208617343067447951622944268626385416250619931894742399368398924010528028952019291687375304403126698502493856061927374076121323734986028917081225964705228672395550176905087697841352804870119071711230623586338475401418719469121717341697983116914664743260065401254580142550840735439288418867024902980560694598314221883467946530045310109813964210771366556786279037780349123783866456385062733253485754570349638087226000377622178233955983932607955171548734727698047509813547470569312815126939284463315252642848945059285989190322174680176157789376287192920485362905750120904377220087671978973865188420586186990613343438550788706717249172316756474579635849684384660887748633723177453363006991566475729540887598768630987682039122133845468230775098686119451356648110817514189789290108091792947791390054316815696710727636177177807310384222397898929555649132877329995903311882186310033540388476802211551282959781343663920905302922774960439716890128962881886221312693911454545260649841001669538347503391574727022362723978142791048993604450953166376525971962960321620318814379113530412486902227441931706143764784345724723069199017031630051918233059150150511033660535745134107142463360882621847217073931565814217382683531995387804873556314574899964076831458776609217433276582521485770943484114281604502608030855627811843584144856786859152681416900577718241238149563317300033755236994019057686323741835412596932307332573986707410787198313313947447497424114803583190813558741059602407861024030676734824778516723011962171914692022210137202631107769485264326050789750125391251190109298352266070496929661774455540387664762668569788867679451886885530411864780529890701870511994320855699366562025177128065881139043087909380822111255247677147779059843834084931881424994245395582548783125368664142370135994459312147086427613632966395478580432336961381165791083320202471216445494056504060438313245544676079290301420499847873061640326765117568816572620469847729679197127661166898948928990855046557777736808941425077010990120866531270509321556626511124218119308077963763982001312087590826444762936676117282495361833185823600979941357576004952251341775496163043106962159847033160786105931275944555619747540609194518245939864315410238911690708386948112465090246597896160551032745825261256588628202400117820664280236325460728818517742435069986)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [3367348036162057254217773277713,4634709548248008343628385934756371764754351503617242751530,27585225980556744479268970288833098,2281338068571817725767095456774943398322763,68704202947133030372268938046584053009469110753013230295802469,1383064406407673828728532546145577278530239,3773469745169499243793140048590,76333480733919323298267817211661639118252745540594908131123966,5575730815229732205030990802560786861124412200,1238057318077922088644640564082,1029112250582999342456811298356295391175542,215210638637941476102529916,3367348039703832116382893663102,27893729109756347310975,69062554065095130656028618819473559329206944293786,27609978303292686098263355354423010386962122527817554957080763664008930203,311030092752880023358731297658441734008226656435670676275712385966,957917869871992644584979330826565202694512481267377078,37967834927237027844941991576745495218207638543423196791333887]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 514641326873238839780253672750086305043352949621144636711984237519160392089096090706030616896234852387196454439484250078495475375241287637155178946542649861874016126888776377284834153146965609072666677445955766074593886440120843314189556054884521160939936896703032069620576513404668695936621804944736251437176303672410991370042459965403282781536782762864351869544486494854824210629951310763059792503685906827907185659721081618388692127780590587828183024891857530102237293304756586917252062324084673981297237393662919784751522726957653979947242276146142915613880465370013329471605968771300023966384610671082152456718005575221970546836626426595007688450272991866341434832189237875029461784429144021058846193133089243201805575752527497628950628463506854059926725045342062225172592495454207242982706746824418223206312574108818746392683713950478632712925529456465037594586080181915322738590982679805070590099279972623474074138445563872449817935024040549147919562896904401749919567767883628668815613297342344931099396868623832923699949481957871045125791001429964368787346439067359873447951385453875014927206461872364697775216748477692501675318632545460039352097133959199473854545926364680047583017706866172510748529723490237614929884528508023132696839394404674045198668705936292430469157813299085852272788018332622704445079589554960762374569429936263137929488703889475240325077565028048006934002093550823871082629282731921092922259839495834071104180016759479420300872885056727461048498339115898090418539770251627419375657107338564363282780717023162389161232598415228035327598188514351163479940769001636097845222462581875742059907240457977048451176997027725506680568492953546660599560333301312208876763953626837129356878796912013444479371785524402979459163297964746053911861761219051841592182541883533368987420096296747162168369456738876399394999495943707370380761004888154196223497522368933071550270171603429191943611894967923725319972885652727348221884232973326744971161318745218500148277587383344907493117058299922639983280618706905759842046841785171663305332043993211741673004378515847715669855624757495741772130285440576792950609700760085178840627469603787647051485528679327154531180395893289804449653745020391956610552588023047890850144655080625150771366588406012779748485232114146473614373490856574492766519914583957230735118235641624955712346600525997994856603885227330664076876933084123868954446945729712688972749725584443793648277677370443599785764272585032899020480356695149459848087815719645907920131816846425400208038935145998939007113790499239027985108180894645294045568482487019803568549961555870310891621126020353840179333573982018933877753956397489139207182960884861024961158933160041480994674856424628674633047612872264506088350486269646950993538321515003621143331155039395620990291350730892588810846175520)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1238086332297592839738391061558,13203326213966288494698800851947223155601105983,25962752021863400093065534578943040,125624054026220856486107741507150079185,8430487556774307891889722904590428911627592919,766316834592951769955332867941532460605958004900553951,2535596196067048590888668554466,8430487556774307891889722904590428911627592952,85976972636778732239197794219889254031569242581274450498053382,1709662362672979074566373262137031475619082,117029329235966936532697866443168507564111929479770574551637068043287217859662179635499948708416906520,1020703978784322644909886481310457933193345105677149471,2337409729950865391741712491814,1023778979210564987600719226209020266912872901259126057,11415460131000122395971096247656265206023865041287833267045270427055949478372430650874435201033518,516713743264822345333927422899992067072294558680275821541452080436,59768045339948243281205,284083832144368522306586779488460398511988863963485591825426921762669369910587,20764600857484104194388218031719805775895969554640877835548828902367886796808186684733,5620397646487382131578964800741877165607511358,63075408113381633817987511030235684632210406739762138845439303,122301957840065586793008104839779738952,122301957820253708689213239555076678985,8361606994201171107109766153125863138524437900922259662155,69062554086889819760674626602864010252902313420154,97486829410307782383684357622013982703104666940042265750758329479887673293321955975521711,315244460918625428349434728003640384049596494442945082720060711824570039419063693384279705933529542458514908488295878,15205901370603643551946212776360382176758029689540389676761780909360500386691535726627935656143400991861378132375459076400629,3172161388225372457773517129531957416911458910560540800214647837040539751671817727]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 10366160747054560029580757819897186828531007180851166747230931883176127921634359124984103970021803588388723090120729912692359075971909232284297555421003869641150476697744226954549786572275817016360414378850549473291561884426430921592286332347169615771256234165551346317496625653035755691424787403361812635951125180613201589454275198344518375317741892120575091809686801191517494259616974557868142755004281905261212539475427978679490114444501691705850225592217313437298172986237280226224729421937815479709697957822205167738274403669564841956783371161491147567596849795609336302087283155781054366119125961941137466137731724058994302850367999625611839562818883483122419137848774414796552371094618652481359710956018535516556644852310767108183505690405776906686725538537357471584800684045103370062631834063926560615935940670296672401979201097598830643026364439301019362776928962367748464838123846171832334265528547609720840808381564175979078479392339701436019872897753826169374352047868506860834171934715123711339026639065075504042724569461915070267472960821258502969473794184830638104167243847069716846084112183632604253124876302990831500024716140869190730150360066255612436947972741616967480351727024927519518291040943575244976015354492452954387264824629530429244293371002595870806757777291885633254731627375795192708106449103973263925130735459692377164606857185496037129862982588113387473132012870811120697270833084966401423888242576931820566166879015881641740502816801895850303158649123810595726052548932345283161863011507218871673268061409213634098039918240489044884750624151852083552692842103482677795536866955574674067042561258638402515228009113812760965879823305190421972402170694142170622298283785659151523056282518984367209751748931564381247689056092091654495136828267659954696063611254950661381954603290181613821332608862371066448284144111526212467277474351856751365813749093900192183388741706136184088484522054112916314173648525128391118994142489163173783299687780249661845880902868308257687051438713196923623490264538044540549894696035672950327595354522419358667150545298945367864353125848308743834311983350961749417119863827627758344430185157954353559292340325075173447667993163171189611211890427079998131604086274451465531379338015008414982878505660853731467666360803374923766788467099597204477666835672533436653267892117506490271361508063611907596545878543622477636557617449873371497902233643788793420571743428636909647285265666537212933164691358130543483501278868025428028352458702274763683321174903991488083598017780269204536122867369019125033573837343883432188460262031314586670954657583439235900962465635467917076110994014827674849354178981753989734467805031636775732791709634294815787585749514006839477334341305246149427102812901114743694158502538825337179018573360598540760313788755266996691797632434276353571640868738156)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [309516887957052179474573039,164174992446969610918640850317843293936,152338822082457663496021746,22717170354137377278219939782125300,3065353296648994053551071210156932329818617591905288906485,250574811974918735781125330947291113216,1285056438107567953941189736894376162518836,309502720497221039396022070,5397422868255521418805795446584938993048774565,204716446001423141654761101031578953639,125624054026220857814309370001683310522,146228061744382194401788061993392826300,1203364073486464627664454459099951452317634,63075408113381633817987511030235645016918895460234037783848899,993831349472162552474134044894261486199061375263336390,422932638772169200518891723834058582096016638541779961756036917247]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 3013008088111263854482141612334570461853160971780268443804808465762292500584733779601359256929218543413284474834791460469440187514480937392156718349301512297668888710712870572264769162910031252842182547850161109101319825582404762578454603279529937362359701642771148661462212670101689158296369576242032940016136685535248835200020855506743050206830225478425916403410987733273239693927744299322779056670570228918796579249823871578527730768201248416437738541454095279637338770776810019741002998212894171859540933848059103110121325214624888162445416277622318033480922380301578280423828570714682981291331663338433683892270171250422188277092678248594947459770239262716566107568724540383097825025807977204075364432557910400657308775167949600304835495236141006129342453323282316798547015923764057741532878170381042619269661338215535396933052450617160639384363874166383945484698545670966641034276835150922203514427321597172009834656259476470356054068534011631125774956094766641374784532265885973898924662787222560450980402164943013809562760335863646164895432696860608390564507016554879905497066246797148846202679899665878982989203283033591763754266633080446095023750753402627941210670257533894557613478093469110022024766291622128823197796377704595367284731203302354151818655393418689702960269618106923050754453595905266056416722885090002378780551262887833183027884427128835284373756428829253978020310887680468162532524105300134754427522128018214000165815040470143976318650644050364170403621477581850879272910714646418147172201923308000133358153863868888934579615442260026399633360762515513552867429893664154965125350308413212808721087374558184363001129141629764226649940300949184363342200159458837329146980284335719981100471068218265880521781492531891112748966781143763767546998924357952657115595374114037023911344562423148630081744906571336137824623422249571161048882893814929209615005798846780103533795433467207367855232172885798940503375137787505303362533823846236080790869431074054198593372216727706798433848827293906275620389565179004187177276793882827343021513785055440032804198348200009106183555975323023672139304666034625301505630109141292127793443148472633578833044475312699880820981390565950902497905991961033109644972918694918416697879474423860127559197850320820755531435220219875326762564332096900314617733723392477606400353301522288261131899216948332475313367536244309058038665606997255785863073139674334919687400509430875172899190545601934600003166303118856053975128986828812805332183597111127957077429429388201320112048355081532347345092721415984638969264884939249866789402134863920749625195790578660462666007967721708829510599589835498676693009477641909571107673077025184428686186600688045654446999723725041000448794607948453093422157297183244914743790481379475022574768325242880154130655913323278259440)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [10348574884368792146918550108347796323830622287,8430487556776011792577930369886640221241239633,6277838095453804608696629464348828758926182320205472622757,1029112250582801256334194618415578121955602,94005263124476639208364452633276485033783106250208506102401913521973389121959579649599787,565760442901368206008756537553891908678769307760224720,1029112250582801256334194618397985935878609,5174273840196140836217253845094856379652008402,170160656396129924546314611573929601492,63075309895968351477100714691467438219549533589971760106858971,11630728444533434820770864643568238490785132578817758643911237853433827157450789109835195155468081133832362185302569777463626707784886783]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 86172396360067883650775694036828989815916610781820701471092413549950415553530332757099837492206953418019734334558228167431898859891088324256796525329414552457224838101364405928229053709811985904659923730940716852307880662527775616711486915969509566863538979421423392551278060467961556634869230930487252172337467946542781497090355787716946581839110245439861650526776458776345937079825661390750108544262982218061211816406302711421362796285947619248753328500535723594608269359156248837876915678463357474101009323786808163485728975567966552558148815012048757918520243102700589290595767500013031326102616916465582511541683756044820536834703299224506056488357157827634369840704019703219072900959836556390171505165752565152751978253156132133380248700694861873357923845103623552300107368678167934337015583071174983780425805881077771989353695716607359022479415241786734399321445183781255052470007670698413279638428406869663756391889508061636132399614627955426801019760425700693488250451488717649041854958233038273000585328474539864927823580036271081033826373364050169974845730948590174857169484969164345892465367350727291817206256185551206342624092076284687197623082014070910898773753427806693187721547535032265091505890487002220653398731980326259640240874422195083591730612202867218192925284407906708066208429720323706852047829114009975641801005723073978312542926760734363626523777586133407786096074735354523515882778765565809095366198934349717680883459610339146063099584704195709525139508973920871614547355321030583543446089593187030647529895449734030270604544964210194287339677824820701839286898397270718229663078516726257036236578197777666945706143703577605403826564157471172699203108577642501099734967277226636873331660220326205821534730586043443740582638727879063215888362581366934007324068242092960905395437984769193015669898790322140110317179980506167725158095225835808193535093325258960574025511919643609920974485009430591895520616563958020025660421910798406802938978877390115209978879404095950176042014623109250800095781764434008022029432958419105939063219797204460764670026815680460935324576886250195868655412961908853210626691657872300332809757830604576536852592633643431783826816797126447955571300761761432265583713938582038132386599090908331361636622263387127119923759201951797237800301307615792678341346999640316932683082300912516502172956811514470782297626687500401935211029936809034294572742874578466455608037642084512585983015994156848468623558675243818997294068542737979470632088190022145626013368785188929124248536459181673223730363718307518851433549060702761981699573689815949863871354191463935898898566530215998001843950256807247813324529199936751436085132323352146615026489996412455187869067477792088089771558162980120464400963636490264298899544967593671101364353077115893640558083614244221)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [631625224633317973170460694487459376163461,680645826161727554313344842987393808231079,15334967532497663145276823913818792,163514516902550386756742648168316201647,309517478252853749068032713,29221804551707462167243,265981390919109371695754034,3367337155829698736965522942772,7699622797707681304822756499878955392691734693915517938489,10274616422797905915971961228651858418442444155499053902713,51426652125835936825686415340608451880478482606060244451519361,83084214534903943587288441115556604841,1029112250582999342457254020214060930755499,9902674299987018401728853652899403014719073202,565760442901259312993048134663142039299367191388285899,81123154375907907434787762498418561778375354903506,766316832987009524310154090458193434944621717654793185,310731423622547238807464930,137392037478635482533587137232419672848993640672227,805871731436195556200513951533279552891887,69062554065109088199120502956135333289444835781628,250576434736050501363267500474975579135]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 30398407836781397480664404523254126552688163577567745042794039025784297118679502676439545534614689895443741059838307897984269737475780578762771637447118421741871469396728547277993349956296520417046681408628522914004252019710629022339669195126928038188928348409699364402298543378391132042568346943783070712848252148264654366435874316686589937464309771302522548485111557209486886655623660224454242688334998217430308784094123172171380770924652062852666889567159547339741314163369664560769584813881033721758739919503115297788602552749287048153576142963965511213144871243736379746092471081829791277746649086839992158673271064744076133787954038241825795322254506244132728413184013917723044654422881139839807539320109393631914560163616331393401856589200853432106586186708758211569423617426220465538711494577816992632624128196547381531419478148860505816288159813494246222650326968160677837462704298062604558569616573635478210629869342894227124075756177927580985262949799247862023074378559161552766710191499844102149841061041101216484727671191616360125158943358183141573869898307768797381047665845166891737417725083613858286917676025665323772374531495882004194635595577475606878735520195920201011789219918171039909929230285266846511627523795819798543537337771623774840192534782060055837443483146940556772041180607321730748794015486665784696531805155717672096341926374489855241616944316182291667127666552499530834685765644142213359186491185245220287222097274455299169053175146658674041335768239954640589320597352317396765604076935011641093276905948407296349391521402960763225813997905408535136052211824412499921240532860904911666961973326825282339207240645525920184794780838491172327219766263548639500983779289790207433038907098137805681493118403538042040515709818205905676454129046304073598235692725344211656893568680471301518570760949721712951295973351278289833242739326715109608328315319776192715305299456710828570784283190039303441464866128648737127193001606093092922347483337404691283903614126751626521241457522868438109723465409190415400557790776456302124610662032644366819629368251029988017198631412155953782085904714154921133547888918879822500308079869598093785846622113547483689615591809078123623959554737105936120428731367509663226394032617857985728961754796634977543044096409415972304435229048581113909473411838595395827524616745301796592575555024114310034064640955948608601510256409196813341509430735696854322961056245842479532502561354691436369554562476979225881699155020944218747647385543816619736710981721891859913350558627160633001753339706003023842892128600253192588324105735478322513544154329274780108872525233637043527960268516526829345307626318807182067751673236389388776687888388985944488863125323583555837515295223777064940174600315723932984774402582640452120164514366374090554256503449417)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [125624054026220856928829599272689659102,152338674418424285179178207,153098006029362289773001891876872226947936019311847,1007315569177674233165269572414211382766830,2535567196015630295672784579903,2535562352047057548636681301365,1029112250582999342458139463929598989233577,3089876217726558615160391935852239370737136809954285088179,2139382853850444941251958304180,49016245059447451456974959276331472565845741807145468978195900,69062554065095130980527350928981202957505500474827,69062554086889818138042230929222742665006821600746,69062554065095130980527350928243189063971584634360,137392037478635482533587137232419672866585288961535]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 383226507721945536107504374173594512334819751762766523699949743120378108829321990732463047626647137978601604400825710057527674543668025325219246248194492822921977218789036886957857925731865352702378683054550861835328106847228693584856149496840038325559910360029038476411108291205042049811793179721642664964352827789108266533261485426152906918644192834808084045546754223867549336345169656026060300410502476700346897123560739259139449071758107925056069066022276402856850745417920248460493222697036249033106934010828300169940723635248886773261126102645902098852500174607409070246206402058839796169423061652592633292878438623699989023224949748320025437381190663560773694593953161035700290466688661022558377350531272945674719645991431269544936139190296656387413418222689574630560505067485466282643947554360466210872197570764936827466306231822405192763679980959874535052367045415932489473320411522518330724630988618172743939583118148608572758943766780254756079830560001345882383755413465030742335980228855142463807224456346437574544255001346766341048449964266828040054462273112822572390173183028927340674152904684260905656209483990976417597058085443048293668503560404276178862041494688019561353832290990198837857498986089726507392916652906592592801938065076873812410851981840505377724679976522254754522196529617165347930127552630942005133844934426227581761885714518273023425953021042529343033502187722550344943195521455768247674426272423668908861733062165882716908933126698598118249783694783966417996555162821006271753196117186707660654370982263199325279227629009825432047986382837492857545030723979449698058834193476835212843204693508612308040885210310899583481663317085982870897702149188972942964369903093824966201077372146776432917665633361857408569264415105942341486902863795374575231122897067049389953423938232698907077399389987350134670009726136866103607130498810787411678763687099961978267897364438753710146828048167887814721924375543587951276784397875853712984965852053847788096413417886814273877395915756159401282921395593537931425255761709243451643439215672442962355705226591230632127056180721537530842463374976541571696555166523429018384426331702654601597072087294414692827953263355140917386254313236083182007824872048432914090632740610773646257255114571532078308493086053583844491992635965723087137588303924319738038020022597321418755692345088982034353019199281056742732069047377141080621819008740979766035451447709371488976566012033260212583891889586089731888304807172209523644144861743662928164018614103734611214441205323643629108547551072030013220038172353192371568278700254016756567227309356256302929855955483070866872086647132040290689319229768181050509973964793428208890976555004550108414718484388574572217105506067373448777603275507538882182555745104568141)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [125624054026220857814273314810748136982,15334967532497663109221632978644680,297427630301329053899779786,706469804581166411454813215797704680363203177387323085,44597827415935543393188603796847660315455885946656439654837970,3763566225299181200211601944414,1029112250582999342456515916217750557454261,8430487556775930613418287414312875150237560822,8430487556775930613418287562121058902882054137,170156599448695371782817662739864645631]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 943785925797413964253873986624953060099409433478667589578831520942429096598267375498795654163762088847340629173762929976637393365927934939454814744676510498376254427352557493614219130603966866284131008666346018093033888398163558810240945994618128636014058893325725289881778161471107396645819276622543914212665029472609699714897262265401826185704939993996201672996814860164784341564491677950632616267273380372981064389472455127384506783441973306336533561999517341193313218919129281083672841886210703159942791688192468145189732542717825511451704963219484616246039373199263418666491718980978616871111189762514374590014694854929498228448269065703167169781530381555988124489533330287833354480194700963908928553672692388762224052874138173590975114680794182096794738899617194098808457298103998427221413245948249858643139593699988036571427412770479325515783622960608637314369946937048759561054177376617113098661426275704231092470625262068745216743113330483494400102551117807658333736901342458964978977155133211761357478161993739419556673868120655293409201694616559744744441386288294044955224676355711798375129364022057474448315306012004562188610260028484095186178508541799560296429293767015282172717918953956314823386555331384286963285160328148129371264944292610247122272355949152199635413276193822795946651509264343315338779175376224370946445078660520147861668137776342119278914947204721017757541717019700095873299772747167661383737790961543971586275143408573105647357837307112813229692129098636810994972142433950806798945623043719560474837570941053338522368509728079396830682801731367173336163580627148879008176811138128786392299535095929939842975604672611631725742580980542133218553761712200580821375115435584542171367623472245325381198914908141603192279226540456472189075249591698060809676247490934441105038367526970634269544689196469442712014889375089988665576962087157371128189070172039034337828914779243047306249732333116589923379263866829607502712513106527622848915326321662359182825147216162008978075883636470310500720409246604166932459287425113377722787439452395134228506034115645320585219534054559283326804590369272510933533191315236339526659469666820085455240252883228518387713794480172115478081305092309364626762724504586699597635994457337185704485550389445214162095652751150546671877687347123968683748920224995849699743998342691297640324524024088214155780348749989172186322776434806858551139988405041129126054533868661261666830099816717264753087749350229435168629957275257732618159126976810946515488832305869928337078824603891153434324861939020667132220832359075263658434469152031902837877244294608599027775063179480102374786651630568746029979549258204841388901837948838738503971048519869613577718945561593119522784200700730494531559058080641253906893936504850671928740307866951818655438884)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [125624054026245036920961415553924657380,85080733846266708632088552369308725484,20771326787973775263238177400582402,4248750463800835442899757461821,1029112250582999342456515916246337859678528,1029112250582999342458287037879993132052920,138852290339582774790191479031923448471287076123072,30831134517650891851615715236180418,2535562352047057557431700582851,112544056562036300632297149197790093957784002818518,8430487556775930613403778385890028338920976878,1137477962461862091081735572135247847143918259946811899,9318219468487574250141576184230227630553028334277884801535]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 2774126732738039433641376271162861918993607946153418573981328484872161141654415247650455931719682062518753851694166220490784756532783562700569079614124538566621096077963054861161225673746865634838748224464512790703485896966736560281363448877680664644476417589649692336385977329383633317852524750190597625224991716010994619942953949434888777017478113693805930788187337456846987796175166127439137502213077825781772453320070596825391697778286070985245670491961600582009719547437727036391725358612996287629700395075772243871600892338169034511964988377389027598966311563398161856270520644395216892417013946765358148618490359127242464284716954962703538487005354900735485609836474570648239861551989077472778727763071309439358897446237453433469157006076735111224137973920315020826532731143576087878000736052981191176889080728118011373595586945468075379754605572194826702745332683856303226051000541165048587449663536214777362327736910412742722010094292124697217531986353912391348404896358913793549457468924217940848701545943983730060973639562439479213756382500858778450707174585789499436741801741260535793807343206926528284211093549218729533230889067104380125371799178945803281794576876202504641429009898663026647484441980525471698801980446559814062881193254945356079506412094456485514411598848461621747676484352512738480382663549240322129540838923567189665547465730368656221376761916066365107367269260416971192703784264326373156394985779399029894340265255463096859965432658537753964415064764831173578025235966998704915067110965768468388675124767174709389946196072738387671719548839357937974603467603501947056103168116173204449376780722521373477612523876175780688110991684594936051128515605874556668857231352106786716474373170938314438999251887914105616133794068752867403854901078913673107778841382654275920041763665817745227202912609282063549625393205684071808708871253508375199722063763351060242112895734507504900533449476638407642077966375226994197329704948628999517864098689487474979203017337547225286532323008254428300807180875076006298396393101198793568578565157666354273100547652930842718307381169196282521171651941614727191478271097809449718059289932371057446172508623442470382477589369706069743982132540203819404745420733614577395312694499920755393425039636065186004490787568249574695427654719589055675823666642628441754085076775711603910574512087326261485615803030950501634706033318709164623099076749245640284810498688908802065963795916101809723950099106515404888442212075883796485778501663302124981158617742984010681950993210129720663179171803148451474057246448556546810216238826684545628391093995381837021805439538172535993580690665047123674250353510286351102734959991685783439858848305454272866355910931131391020503674531704117540370869459226453102361575139729244174006726925249762503225391915540515752526843280601093010320)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [15334967532500614858515797796909760,631625224552188303323635254974906223981250,565760443035199899789861839126327542668467862330864357,94005263346817352640673492591627596835049048745212994342838966114692003521297266621739756,8484278483796145372134104422858002454037731193440931869433,1399366716832925182619358233024632286802752,2179025949326311121231114695490,1465896314926130992763961635653,37967540628228977287784246146261677014286914396924319865140040,51628279621888738962708654037755713436348334496606653082661714,37967540628228977287762467410164739060166584046323614922634074,565760443035199899789456220660532668355728608709997425,20852496040465359324375874851795826,37967540628228978090654632095029499472198216449583480228967284,1029112250582801267214526976943840522859384,27893729109756347315065,11463612144295323096009320164200513878206378964,565760443035199899789131672380595492147301413624280048,93909910686067286802508354413826656044999457043455]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 58848713010051213350838014835545543708131768785281971783540236297734881419828492959073985223306496787075036952354624369114854067509414638738923562855266370403194606595767528768129874412561058346713260844512963890240244455045529794657520692880481074250484732329855036607271910833967471893454597219935220152091711665050541892219768875714516701934583611259734606465824122357219915713659890210579384790445091939755497784959575816838533669260262255156293303759678233575795977633012329692960764148447891011029469605607604221770654328933079624727142297044497421543497304746036002397197933336057898038666913241093889199214584773765477203263475921931368350806159186755393899949060049981336722552331291534456264873286514859789433018066023923094308060291318262083271186607108211706362813007943087959850860371162495249901008766250967508361922604750140739787072708511350428938417100009366288375894792253982385741361243873775348403248420659444963891276999500090793983960096996197320431026606658172858689629935742439890364723660091303999136913918792892354102839169239931187382029217373255926133935414013247578401259079673007600559499637356472798834953939620611419276681150505680976338114105744445126735670845107765887290901238519053577246416182097380260135464764156894650369560912056677220616840664720190737973760915467627574793085740989738862023761040385239495312332685621851975179248958743511457638560154890722089868571007320071275711142768135805375054413608977350437049331915182831071295928941540685843942616138966701121216364185526811084902030589804702761359892894137053224542891330936647979125927664138865349198112504834306798207510141405062310476827265849156847441606118404208816938302672381667062302256933092908610039340332612884713284642341276955251553304930767656118674451118069336436566093112509458725145542120306738324997932650880947354507434492206934887734180802283240585453660321931373453281323035563251003013001661832718747434551604573553952503991042543718237776329742712780514444735228420276468398796561632026168889893475440098918140741206392324014533647354621261993770267081877029068660891512447746248854064580357466046128044058177711865249015471394629350242343331828935770479595825273433299013676045025001358092025217373290260915552845963925040000657212310036145065224583863176119387071640855348515625022959384813768872484716771882570295330598323071830019465827052848148730707188243536405049045759801349422054304577437155984975786033184983447918024259674912425725758103709638913387747985031322406755753606992313458110677557779112355227089663350927136969072495223888135590308426981886260516621877988816501405731193577213409602096347139243805889176770021413970078120180968008113388597445853759234079337719200636710391159295829145639718124376682171210123533175361229818432398706671983346295800379380958347986128)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [170821132425894187331248426679979668724,8430487556774307921600283109335609780127331726,8430487556774307981021404995033862975285294558,135411646656250860905919967,1822462948466465548532703852005,69062554065109088199001644994409622250825850975743]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 48469274787742974380298836615257613814438719295845234678731739883213908810337981753142479097377857218398222623333770107195630543033776017575512475084572509421891889246607757818874818097103386447378440747874260309740129195455221528749104356360769988001271751673038232435830687923313142714627736218326868719871725644984619673868043926979487356984128292272832677684888396407679940157857407099922167541201724503043456165256708078202843586713794188256395936195796094873780789001352655947436745733497109174709245192910631030606812940503339605747342074620671721445930269061438132350827876377209849938209176735775398899436702079218336573693032030911329535759412449809248920809541332054486275802566065251139247733934855282704726840070351094072386377144753012322314378539857680010722574685113031011007420819748030893839626321280016920572653955600469370155815020310000042135740484897807002563678322878718289094996615570262538782730324042092878053331491482792653562923408231135226119717622810195144404743511484714827296344644075977774382363557440739261165764509780345409633247113876992571585385862165998503006576993768311756117113009022666751364862722372647895012512587383045430983170243314022062979115048756043168071677177432184701550726021717601693160151423006639068280188241655496846022994632859360733495774778501327944464021702841706145493831564017685868573909985722161278118425379889741966652800724233971038830953347490058884493161715926945417422268274589575168558726257019793527700356152726866902143271072799063568164448290453174237824660746124383302647131306883650885453646125600504843772250157093303666462452156758995174527699897736673553975765364172979449636551372552106508883069648353581814564503736704545694957974394474889445590300336827666103338437491471274178765760898856006568252156629450982597208502172566507225369575109111434034265668894281946421725522095512699602606016172909132090685670894262632430018553778613914582816047671829859396220726484660807293829383517969935121659462062356448202880465755897807640183163150547299263849839526663489380091795075937508030935055724299429371220612082448051591103679876993817232086380408958168413737204197605315854623917090819756797176645533608077548242923308558688935486502086376952667251731092881014456829743145452520408136575181252072280151545282221837321689862447265746145348762728269674538745558349889038439867289772818854858075204122743482004191709655777672704733322712733254846157279893076226771196249969808253884044016043703775794073597038603476683533895603774674365377187550746206720960491954316150216557226289981882443748021540979902887722739550561498395999263522411436454609584879463692895427696684891117000730187031354878008345974108415865159453217848179319432126145727912354519492413397074340112910827053469177491627052563287888)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [15334967532497663109219433955391182,125624054026220856190797704536819791567,15334967532497663109219432075687864,69062554081445300267307225187429365555920276191174,4634709549344357579077884140210744057416829283001521043428,565760443035199899789780739214191095082487570911361008,206412274612417736982694559221194076070960986140322456068042226394692687759277583193798655]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 5661314173033930258842023513421968340767096122252891664009802216102518131918968752751734943853407424895057822367069623601992468661585425679647148820832384952118376226740178811505625296136193778208045948590150208966685348604637167566844908032656934291362700144183819157964178555363649733017492804339622036196675922543162462310238217325235966719353565000418442459075135510415369156130073369003711265364582429204694427481561712004205059447360329754976429707082483234617285195201659023747002361999592662440433126127372310604490024346563278340816803336826001758133276356092600597192698755150016496671539610862048769855653962367316418842056898046334875024484136251075716725410872684539905368256909122644045179550906912593968324280884212216403529505607633458741088738704808425435125904115432854022322759899138156426203995083749333282400047098608080198602139371616771884545054783111882453364787113504821907773377375250211824405647148565448486376635606968545565071985377285426531095659948992436054321682970666536191685497779584725955399060637156421094035683872978745098228726724977853177415695803918713583660668804690203525891206370343024857853403416504395206173948172509985252533039808777291867458322363576279697397473562497019174945389951238515789404671354092275714882144434213201389505248240100005424688273430661396972241737748474854150597431953113234154169408889480072938401174039003940065073907762109206252989793286866220430513645284074501635176520285105371996241090112716313385589722391245729638620955667077609554565484879491268509720572912348612956039136906191347025380506308028876840058024679005351714456228710393584290007818783430903155626237712742833483614191052523228064781955593539048026120041753059103889299176793898653642658541918940256334465623487291034353057701410231807412154789915647825437525460669084709815927505233414079596376018376516295410448342983977763358106737699542394955135229335689321691619004209255063155034750874037945803036208500457391977114803524296788865446288068647049866529138299197720256138780406224622968367011242033456601003267877313018376802801307758088314838741167134271509767997957871593266559076620780312537027952863352484203044279507240487006024166836628031692547922193600181657172044934828625396769778417295538335502688094977002625006612864246422833726761186182963166080586252648941900343158814842393454735070580198570941418311830560825008374915497129979756956845310063866717641497325736103874888561642390002912932054987614124296816663575998149858277482961128831185836260436319923054958341439548130823285727129895203144715216093106961912061479444869079197509429827705710872475972386068605418575936352479457942630083564950765587617301738922461351511816394013428895061290481427763857682038470812115466484361820495317805953725614849)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [93544535342084064645872403783334434021143666423956,15334967532497663109219432075786723,125624054026220857814327384399924361721,8430487556774307981027451690617680723245988349,1214271058674359282221358012945486832237055]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 21354578902230253834260552610437903908103728300942460972551511467885907797961416954809018458311143060321591809024582768914663096699140326091702430353088709645863248776764749960835084106730761467155818641497030943603136927394235714577014937156393376098025168319180537037473992001995503952637203861151416196753917892881291940552184151596477181676257253306834697437822115215598535958721504155956275902355464459163041087470398322611069054498901816964606923571494843864128116832061157884116742159745502507065299798939081406598566613472421320767160737141251418508505047814750136691826017553032448509653165893687294861950099623763875809328569417407995938056579258815634748522692351258664103707809221043878940342866693866199402589410407667200803808042670168526695282760047717784288573377456191954507533527864084990673266854966905943030249138953960023485768388101478423531475979684515100244340071835037378489538922283516841449276022589842831891693314549820892572072736817718821939600890625330194498762502757829411325622733715547662476237609939565759568535123939152775040865034004469399617480077449948503650677027907633643722161049286717678442957141039347314276562029769390790193243131527350465520580168471411586989896450512059289712976037398435054060790982665142205728453666006726244150213111637477481847474818942482485875211566409170673807615889525121746922719649987250505047109392336436047705983435198665804183143107812354061009346404361072837942295402365274802804351044003241702449426943646737718660416081026629288904280188584959460931060976836687780880496956862428181977191165773517032041965489921521197547860783476312964476944755793804771850540856979656368866273093864693493456006674447237768586490331660114382123804318415707454911664324498444239263340685971215764478305033174663975346883968073821410463051788973674158410176240213724627743096282974483306275555386274394320828110945415248991531521722010465823043221700185195336444780010246043972215668024339542518339275817406620681430670364045965901069946042891222289957193904008415927735736922941427292131039943990293145400288366482541761138334302624996750314000176071124190258497098077010578482306131438547416284945565074311902573690097141877761748990744699942640454504808407800129808528623042099595206105238573091538329124120285675568728235759652806409956888550946680830344486260959500028320024281700894187076493356689056961702464259472414910369930089116059393589479001673531250594252227515344021896640013182400109908204884683818616953861354942638190705735081722562770340430549534983128297347729640541488240991165613166656224746240873942272808463118118240021159091716074908336269154359547011516520645002801936131039552470728591653716357572636726982503630617455228297367328537457156069863256220576666324305789)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [1871944278869343641262137735764,1029120227817005277270008867291418882144915,1029112250582999342456515934269532462676681,193449974245240891696249597,193449974245240887938153215,311030092752877030203199610783093406351617173087909156403467320197,411048357058066173695523719,3367308141019678114718908316552,15334967532497663109204043208522634,15334967536128130187122629408127883,1393922866497201718997359781539946479516557,309521021180690181391154074,125624054055961645444657938052987419615,8430487558770178463265289405601459195711257599]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 83898322900197690709758560247320772947943242654916289443692533545159937518789647883975982917518887478646567528233922531091361060747453247297423522929979953062060752664978992386359883087986251891185454409993387201655485543059427422739327150293453435872833528483768414289120095714252346111454478901205743226003364621452751146870102290387138412240529660811742881393227915895671621074147720870708424500087643964306036358950013124900740976672556206954753201678604816268848128332023498453498634084400767516953766341740566146636053696479582673343797298712397951888946632723340911778475963371318994398764807007676808947258351093621574364578251067740106871182352144488734806482694560952881574086924487567358334414255496314296218661516779418586887086400089829829100465490743826940411862579268017227919008929112725335567906793113734066823760940307672050231551833527892737602983012157199854649928994909098294149758000337495714063588841728679737742146888171990336784131495380071522866787964318134965279646801951332279534963371949226941077270084935564243888952624069952236262822768813741808894160563210853088609959897435621324041333952258765270839951988266047580806851305182162077743236806024227015591271606901670760171721134523205906715958802897729386443610587186289831518894635685809940431098584830371127009233660956207387110184771731782367004662049026789158363032032020989368836687317865159014381703810276711271722945525581031950193065989209303545165229097353860051525298635188346891812310468937522593139877378225915546352042368506717991126989229932148510738100777551736118840439221468295827551222471267059493910380990964994719381277606694503302647412922812837972038597842743455306522172770037948223136283857896974177859716342734872616778888645817377320251527530181174529397254919384380835127709880407249282705830097077122403504349488068030298460802307918811370355296057818498801968230396672951883849532884018081773634624978062136542494482090909971101603247105924273221558080287123089639145457032102508989156835254455718090885399687138865629300150833470137676735801277014857690251110383028816761053628621072855824095781549705231050152215233538415137142627929282624461709232479602926645764622224989628640450292305411928553629299678518329557756343702044637118804910699619375579871073864997704132420712812736211116812357737904364583531873658092525327054525194936259496491375611511842965432804691590600177734779257597143861661610236711746272891287492555505885034000411999824623658930656287593262674371630571336952958401172120747310948325996459621459445294148608820806685254281329177683089551869606216604977758640679784270499610843221299972373663974224230465280924134720372085754124384964768967625374878539153466212433858787308628120830079273214217408630433044564271810721757548537161221351433071374665026063336103653069848031773963680422523051566974763865801777)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [228508823104167924957904363]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 492 s54 31744 (Replay.Compact.unpack 492 31744 937744758603986552623984308874432660339665477026034815925951726477552666279853926576089638398704597374776126189688585295365068565156971951168645370418033823249116730086704772920446591688625077619119197936728786762236579788023502683569543868028900256808757739640567938499973123362127616879937345249220501098788677362168809856357188881081514668891624396358762920889307754562636503539103510598913246660707058174986888131747800432111371738613125939763642221636565589939942287235844309904589571002014677388564815315639801035771161789634986727289268080204671286635170254001004580346719345062351962446420977480577787640561433662481988020379297294214332583085140917817553833790038123023834528468197641964877891351485505642918789486336613875983195264190879699562584204854162679548027558320635238264244547121509607272516109319197190513083019916278398274710313532190608067945998986404369253911219252589707573054767015359988808938892302418749634697813423627251153880260313161179160418143346126270155107924324181330603532336006536946893129768426963165866001914359740981143753458963033576216685485378041396087135517779558667376593729112190246718160525106811624326574030256419753315150405244081151293332171740502392766095377595518886403780155595205808358850957799790277371529878844001106343701078139216042432469575319358671523388349052337724622637849987207317746271264518694769663955692174622040796683861690955512462387982114041490101002695260515462410732970756945894008819204229148080573832961154972407146807971381950439711848920037878532126017464781907315208473507179683842253228636676872991396457003960647942382631139167346455813842537166143948891565015247235748464330479092048157474600914320194602122615668701183190210497388981810828858794784257872849961538374031381746367360252542952721180794248576460930606061058612238693916152259184328031295634490694555604531274848539460378212087611991513435903829305310106878986310194981469960738118183903741848205207309749976595303173165660523539297357832375424020775190854920997509619561956070878763979739614955212849359514347929571381362905727045767884128094959286688920558443766390547285139115745926742185699441560799338653673163182789052786569873494452117329814939285270689440401191997759803908936239685828929897434473928245178286184545415577528866329318621412714817648079222330906484524841778847508970463386223157030949174863692067382814439998832369741408428201089835339886358598468901204408543855652709274832153578546631434903043771596967063553783959226583579234116371451055058210485494250890247909783085472389592612561844751364301788455557478118570845116599806943022979696902143938774865064155231274120734294826470970553605213597535935220555548551205593786775744044342240341885)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert033455.Roots f) : Sat f 784637716923691907445185465004029467292535735085736919040 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32235
  rw [show get s55 32235 = 784637716923691907445185465004029467292535735085736919040 by decide +kernel] at h
  exact h
end Packed033455
open Q7.Orbit033455
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed033455.last (assign z) (Cert033455.linkRoots (h.model cut))
  have bit0 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 50 = false := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 74 = false := by
    have eq : assign z 74 = true ↔ Seen z 9 1 := cell (x:=9) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 42 = true := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (784637716923691907445185465004029467292535735085736919040 : Nat).testBit i → i=45 ∨ i=85 ∨ i=100 ∨ i=125 ∨ i=148 ∨ i=189 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (784637716923691907445185465004029467292535735085736919040 : Nat) < 2^k := lt_of_lt_of_le (show (784637716923691907445185465004029467292535735085736919040 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (784637716923691907445185465004029467292535735085736919040 : Nat).testBit i.val → i.val=45 ∨ i.val=85 ∨ i.val=100 ∨ i.val=125 ∨ i.val=148 ∨ i.val=189 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
