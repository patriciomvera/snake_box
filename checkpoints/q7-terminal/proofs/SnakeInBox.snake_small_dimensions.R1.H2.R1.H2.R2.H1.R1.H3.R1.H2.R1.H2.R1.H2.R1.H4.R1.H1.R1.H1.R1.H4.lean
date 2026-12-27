import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,2555188035206958122131335024643,39464374276,52349276165,43759800326,52349734919,52350259208,234555518615963271040208905,28589718409226,46181904453643,81366276542476,151735020720141,81367350284302,151736094461967,151738241945616,151742536912913,310099059052562,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,2674044787859293621125191503896,42685992985,249064399554955874580762650,37386885304347,72572331266076,178125447532573,72572331135006,107756703223839,178125447401504,178129742630946,318896225947683,354081671909412,459634788175909,459634788044838,389270339096615,459639083274280,50583172649001,59379265671210,332092513292331,393665164447788,464033908625453,340889143185454,464034445496367,72576089821232,72576089690161,138547324489778,208916068667443,68176969437236,138546787487797,208915531665462,138546787356727,208915531534392,208924121731129,354085430333498,420056665133115,490425409310780,349686310080573,420056128131134,490424872308799,420056128000064,490424872177729,490433462374466,217713235562563,217713772433476,367281180872773,376077273894982,499222576205895,499223113076808,499224186818633,217723437158474,437658516033611,446454609055820,499231167189069,446455145926734,499231704059983,464048405712976,34094682193,3624840776211057328787723587666,64700649555,64700518484,68458745942,68458614871,307102580146612414585442392,248518890000473,248518888951898,565213677391963,565213677260892,565213675425886,31947657311,33021399136,31409672289,31408623714,33021464675,31947067492,31946543205,31945494630,33020809319,33020285032,33019236457,26577834090,26576785515,22281818220,3664450022650534889795930886253,67385397358,66311000175,66310475888,66309427313,67384217714,67383169139,60941766772,60940718197,56645750902,302267762492004626020765815,274910391472248,266113224183929,266113223659642,266113222611067,274909317206140,274909316681853,274909315633278,257312835670143,257312834621568,257308539654273,279308438048898,266113761120387,266113760596100,266113759547525,279307900129414,261711419117703,261707123101832,547623101763721,547623101239434,547623100190859,560817239724172,543220758712462,543216463745167,279309511921808,274910928015505,274910927491218,560818314645651,560818313597076,552017926656149,552017925607574,552013630640279,279301456892057,565217435947162,565217435816091,565217435029660,565217433981085,560818314776734,560810797535391,2436534410725430145571917435040,297428516916237805762154659,3723878398533872686337485443237,25962752060549764298616001279201446,4864100920265314476,3723878398533530390769667051694,2466273990019768437023133438128,2466273990019768175309298045109,3169281252668908119269103407287,137394981971901297703154017400068327541227433693375,2416735833167915001393829548232,20852545625784340100362611724095697,2436538037502888989452999004370,2436538037502888989459441750227,37931045989389130797269,1742457076272376373774558372815879083135193,37931045989392083587291,3169281252668872081673844396253,3377255188124370147898277368032,114634297569,85080409278156757989700030698426601703,105504411880,108812621969224267347792112,4486062474085011699,112483799284,82955899125,111413072118,113023684855,272040779628483008852365562,112486027515,2179031997940428338436793471237,16771320209857839734389794407963275239895077135,113021456656,4169522296563682141103287046417,24989077562165678022353924045541650,3525801946881099906468215394594,3050424504443971339747316076835,101210296612,3060334074553449714211733901605,4576185047929950512,4053716909857444157,19797860331229861368527598199148864,33208048925561006494020,110874038603,83493556556,422943688359542373358862596443884095263353291274830089950616949181,30830530401702795198840671922164158,2228519376366713533253748036040,93912631899721693454113237740204111970908475527640,91354736322000404238871696558070799905470419145184,70546346100080050501040694443393794261394246448929655231661385062195942533663704084946925499798065660,11062514569258821674437085252897974018289963519]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 517045479106135678225217923813628717904374318042008306710889125081432489918615878720533140522535263752751500220477873375098167427631606200757637714357444256699789288064605948607142175229889396829928715932571764653400428702823787339646008313527335458020281263991947868719784419899818662248291013532578736754217210368152085151899046627567654057316421357094671150392608776741944032581658193835284214252131947652355118276624782419356272178486502320102507036926833200451587299424741985338115618765769617371994443600243460097343694655911952117564695928814534762105259252576208827295534687984027717870013002572473676951895572751359569783571519666294661914841792322036332245227293222484515185868431020048658216273979487039465398017548282703332988182565905256228636056429834513937683407784111043730823336097939013815731724306124119138870197482225302718293753652676955914476190089617453070584023530845084740120673368568616736552720583994561646141859557257695713133744063006434654896766266380266607657459334139808693574905619257772666502047127039991972073754182934429827100201430526664966310478269011846961851651941067912205917100847525714961521256501276189316605717727975303189018737939162390459985296203267201465731426496881886979699194980306222211782709645135177873931567522962169482179630743820957861297792381573579635444454619375028853747963282517832156450096696973310206882687062832456822396085294716783917859119784269396340958939083636065832234311626203428505007060053327502220999474520544742772367786806333521678291929792573085376528575149287806724512220946402624607494201921431289995687096269402067776508517021439670022145173931020888430765858771111802962152056561704691612957686692785395786903658562325382391553197498936575154107650866273898796153210833917355128597473285445658524878146075764252216215171812522987398906786109973710034675115928263260071825602992185854901308354783540509937718662492890603494586748507477397415296496418866230284246369854522988852358762235505912520604757003738078975818801518543120037152963056500986633056887179954610404828512499025205032459197916935764852383168069578057689354541478111222083751228788734487329110777273617979249140432534108219527075828622963529297212374273350666307736362731395531821283228369263678419561575427584438420299476479774556461915406264192711027224554013562702907446514839971709817251370459924660820022633541402573363199189248828664375334643478676457639658925219287862515279382553214419092787622563663337048693666671651506876495560091410074283725674090660303311222031353322305657425359455350520354545693251044809603173657270367740982696452047391291017057517242442938114468088733002054668675847805226086022577594895030027378781940499405407231397085247709029959818310103655053026869157275809012247877339437770042731886883609938096127734808963726639476544609277613679258443751742729380198411312952663179265652715622683831418167162470620692201742798154554990467799234030975991577867707589145386018887724846232967790041470794936798235393619264959506195842590384919076045798535833042878550573034070525998117371519665492904914448110191613132503028993485769955748698354068556492340549424006998424226921647293414243606946066434142325539379362510608512328051317301478177303695228333056231390528255630236991980102272581304688751522233261945281348555006868200600746912419968387638296531459400406176154735598352828788303936026117586204670124567310733710125551075843255742018439219906461843327609010250419254732051620453144051516350163947378323355607551783629370622745512184313026430356452003016391843341999260372043962904594412790468589912066)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [422943688359542373358862596443884095263353290093968251055734592305,101209510708,3458898668467163957,38075268793209763009335,3495149591802811193,319167042135229309839872826,319167042423477280056841020,29517817253581004346173,324003335781555780356019006,25385530408289024742207,30108185121534821667648,593744332591940,42417525576,336089347386791491111818057,336094069753274360757031754,26861305980577678693195,31583672463447323906892,31584104822205691007821,340925640961069163683058510,340930363831959589640278863,32173968282603196322640,43388579617984232887122,43388579648770558464852,4143681137921823574,4143711924247401304,3351056400671380314,4215747529126515548,35421207775309452284765,120960507810654,120959970415455,402469848453984,411265941476193,398071264547682,398071264023395,411266478347108,402469311058789,402469310534502,411265404080999,411265403556712,384457006108538435426784105,384457006090513040727282538,37487243142353931670379,37487225116960305910636,48110946171231213261678,4143751515256984432,4143782301851161458,4143782301582562164,48701314047981123605366,4215817906461676408,406215605132538870822867833,406215605402765843581375354,35421784306439090869115,191337842971516,200133935993725,200134472864638,472847183614847,481643276637056,468448599708545,468448598135682,481643813507971,472846646219652,481642739241861,481642737668998,423142632912737698654917511,423142632894712303955415944,37487819673484644782985,37487819673484642947978,37487819673483569206155,37487801648089943446412,226526510551949,235322603574158,222127926121359,222127925072784,508035313275793,516831406298002,230925093016467,230925091967892,226525972763541,226525971714966,226518455522199,512434433659800,512434432611225,508035313406874,508035312358299,508027796165532,239722260698013,516831406560158,516831405511583,516824963060640,54014336708352823989154,4576185049811194788,2416724952245224838518158955430,2228558066273847025726026191784,393640733709226,111947715499,115168154540,494823455626158,33208048573709768364977,115169989554,3733767406867821438183016108980,101211345845,27585225972093525728077428048925622,302259497341767517108802487,696978715322273208261364538733333513376696,582749216314304,87048562510824029707965377,261159709220025824889738178,110875218883,79794122149425116526810055,4053716875230843849,111409927114,59622146906760527680459,272035318491314928902378449,112486945746,102285611987,2466273990020326973548693033940,102285087701,696981374102783336587683127520878750471126,128950532044904612465469050751841080280,494832045822938,1862241785528995819006381937814351081313243,259947093583189105867461597,24989077562165678022353924045542366,2436538037502888996056511517663,2228549598922160290212132721635,3733733552221550857218265715685,2228558061993193411772228211689,111950074858,102286267371,696981374102832885625458049498727904449517,284125610047548079492371438,91545703407,31437053366340579103728,57555030535047049516017,301050571432061097470530547,85639795701,110875087862,3377243094290768918002879108088,2416730997464690427725804639227,1010238867064625609743764952063]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 343103631282239143552029797682017258012820433247271994735897408766063081617805868800356098391861253137427907371856483122419325149470133403660813657902041326719833019785206371780699511601536992789284182451810649347675505622827930090408122501756486683848166164294811947614178321804954579895973003353635524821294311783983564082983655784449265450634920619225065114698932355909327801880833692128434512683935715686164418819099098417755109081348868938504935665192205564199551817399516836893637726898150446189859091413371350106801492168807424760092188859890733354861435107835288124146594894848680000276185630901271613124775972454910742495667118105318034141169350876551454751537862327246778063082522128594552910313780800690368027396540199577658909797932941330659036979161313215157689392448657838710858956547328016228395868672390999771196370267599026674114934847873251095342534819723278798277552466167413032731237906366201682748606201965123079981295729992602013165397310335489611765772885994581963198005471308113011591799424289290796646667949397748994533590430432949818192784961902576911265967775523512196066824232184799131327868075266854328992943001405880006484055634552855606378096420079887189514798335621382948931525075837571909905617009161780701881461214181791764004332139601919847022358084730533314520130168332369005008389004328649755829684650964101816522045578779379492768157835838275271240146612094547527433132039588406866637048110871931773423467449707402189111801716221405237154828992354235835423606964255979081590885217774715000729916286323306562905723699891425740591919808417903918308950831933864894333032018757362788839361658914274423398255517208826600498674765733444195716570293689404529704625245498365681321705916227412120737374562639584912154890826518932054168186777845957659514522438675096614542990633344208557540820972993968943588764508439007456866300111210164460953979205533161581415770617720716499432166358985887043492700647035068378127096399707630168959359027742983077257982853478608156843776833046614935695001493019179851517607909452149778161119015579238515770525203355895379377911815350775575486672653807159073951887400083066179418520291908994140556577726286415264125159042833256282553740189735342858400349280334197631748841884398815644252731981091611424439966254614311635640439440400217961785049022368662376324158311512143213204037087211219943276066684679855828371794448952938379351744173890497236382519684916853153102364802609310979879329722763539848901249912950110862834619567564548968703759156707386922686083631243773948076387637702960936728525829482765947816805917747342378716096360992661321682877485901070344484616907961600871936614598052970592784384332370672630013812280918645977743034792467348313330344099259410915458134104613916136700691335540060770843689552096674617135483658668965637650292718565878166314077072887850461477154048762660388034532380882608940344105880839589939350357887585497391493526707863186414475953708172176243248162229709745820991174890578466095698074393671982946554300577334557238077584524042398279913503971666920688650477075036485504160081871405301381965383350275734946056228293410354212371826899856756542318235185763710908632611058636747351202357315538454835640979585803892522624984529978920544581481659138761087390961)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [110339462144,3763492480381300654498920666113,2436538037502888996050068771842,3050424501049698376993331090435,170824053806043023022295330845652620293,111410910214,696981374102832885625458265680306111255560,2139420335421424096917827752970,2139420334093006322031607288846,1361279023846238424187659966608034996687891,3525793482629348993020049101850,1938453072505084509250413354159590314480667,2069153403604909313644324564816467725259807,1000375241302389850307337262113,261154986114869045418923045,2228558065830116179111868961832,921985761166323596497769081881547229784616594276521036,295010370147117771402613838,261159709220025824889836623,4053699314454565968,91546621010,85080409565397538043753073525094224980,261159709057889641234732120,10385792168768809210337252948448346,4053730104536011867,272040188684022335027123299,116242682980,265991427100934532141814887,631622565933907760608991022519300987163754,297428959638095574791591019,95842636908,91545834605,2228558062140731386156382819438,37488234042038052164719,4161763684406006897,205376111140952778430257856206034572409,27585225991437224429762012187858044,2476107384224474260748643505278,696978715159934722614811496354023416272000,494823455757442,85080409565397537748298897181458961540,20284638161718386992835151904281734,226643191116515259533446286412783293582,144237546115305532049136850800791131294,111411238047,28042438110221288936609,11463677508422189054405244529475909007423706284,2139393735511185351965554250932,80426164191528603907030097120327242934,9817646994826985257848702226797751,20122269936480878729466157795513530,302264220284781517201020091,4053730089503626428,111412286679,94767060184,4100168640143597696259904115929,73448664821338147038643200256491833352631467250932,3945498561837077785,85080409288097760022554100975417300287,144237546115328502820895684005821289799,3733767402144878424183733359944,3367337155239384912206964069715,27586226367891141321414389369804121,4630248025538696538,149556162484566705169567781983332767122,3377211657200935615718815569299,64474616915991933141948237692260455831,2416720114327508103329702647198,2139382856949714274574506661279,16308642074410163251949610936800677,3060299007143878265344639767974,232515751555461711554695069486649339822633991446286481497754542951833364993483,422943687770911412818144480414540812608206775061547914492031407591,1904749134977206898324728726232659319782995871980569820830635177358921912606397951]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2500085926100637470451036171215378007511695405449642539684630411426825862919456329829605656104347609881523003094645440676469188668751867080221247314471231208363066649653735652432111251109885503645500458008109755026566763394025808828724385414671882618481585281635658920929734939864127700155358357636316993022342474630952281574257997289861945279411000729911809575942039459580338221036296202984320382789410725909233011375317774631188056939460998509177714855496125344520303683719813682374850635749095382828719990189118292298492367493052151023412232279752230718264162971752033506297990057329509655575611907800635198900261224563917352925819601666277697117424254229686050827657239480978564062052444838443926130283076590506757293173836325443648283673496881297559305495680183569931370618549107130613058022426806459651154671463856266282447169194282150550526312127270855143324505563442677943790829795304666889278186665179740827064005046898243549643951611422164627268405235602911948666400737605150493657017560085790445652806714043724824885017883772809923334679797730426845019010565629305551344732857397607558093735734213629871777048730368006880372163390690547216624218336132471207789645116637020755731759817796532791722514580858303568172670062733875720164048100058195993500650896181010473853713289299447913189644677331929026015727968098619441137332033039495647927634271707238163646557462658455899522209812604897789227961969868553820313267255151135773485875099950601324703054868940163779444729162592537267481508880120526533034124987301495377084812557226036819970531868113977988048598831945956278909004389148035284838670542309116385999668547649655274642622867332604681727440978370584381938730837780340056676110413905647982289085208493628061664284946671004636355828327212274248395219118831485460865220196229796094666068533329066372765123429711238333910387145347406115703405006432085073565247313441572501442751251777901765215845997431628077248950417671826986800859013990163425742137117155867663042039969607352102917503765968279435261525383432370072343953087783911909003515326495065117411469065485633364051465022013404554907280027712782251556739434304777737940967359469412264486904285944639374510908751175263017793276803079469927530574466089683275868197548391391294932996730849796731421382047962846000738738055266972709130499369158314796611101421431584666187414829715536095659534228108080300999011879810103510063071046569796800766001872505525762094094231699750670855219808419045628611819097172957691874261004754404260078357204559596075777055937813263234169949097088549358988880563947473491771306560952729836601322201912565402788297974608998064995061114486948334001695661891695813345596529033454386276026885514835476423094901401391320433218907512834506072341022481930990995481134331459635471442885303854062462142679489569020866783561022052424826564855770779916766107818356335243350715425305027303916922252155871768722247520737512326050272698888573872914212411449387057087049621334879169788683874056338123500729061573642657205830461513488121365576833070363801476967532796451710)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1399403276444767185654733386991981310416439,3050424500459384547833505519160,144237546432320941981885463717309191749,4017560535131854409,2810380322126337713,528174730519450320312138233037765252355764,372358007887384040822150838,680629206268005461438967480009559093155515,149556000185657654761227931595687499453,85080409585215458709241513236511725250,2109692847745798587875999356612,80427868003064573115442602205338277573,194660523972894921910556367,243021246106349826525370066,422943688236885848808833307343416088915742819348293343766313604953,301055294393100497089927063,1851279645574548188374347727761441095817119,601691827591811433266294647457449307418130432777656232,1687985307649861127426185258592231353817003,457501894748948728278313233334233257878665186377865596974445926334,1104201326059529611612705151689084429609684516109871431779041666361444735082841718069416597503]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 93652083595550845774537860188726591123428688420511893066775807972429328230387190878792520543345934344100943685663008525845984918031578441309400864796620325575302135047216119262524734706518558000547689529629355968217476362735472106301392822544688128476572929213981740017942614868839006871695498935152904376327871234845898153373189332842945413073419616896271916826185408876169553693116292484290793662863757210455700975534870811606500992236167321739399900499451821460284466754984901728763211283940571994823499451650330853748624929375309942948498752791065976788220509716075986315140582295628177528717078609561157245275412521032852568144272575058240973416513486904617301635103943233566911408072616257989318043335033905946728537547453424430470985781797342996566689890250034790048932984815981458783895992885899883910852465396665780967050140758437170682372840230263013519524357382750671647827797929340501689214836117991373666345622085056823837372798541538488197615275676809050087906780804991353213025233918751047060855239814715230431438549138524768374992399816313605654923011824833801932333395129087520870021198779185726692410291488709838639159052025351392556858003319956532359151495085145092072896563331903849839722994371598010202897503560864438480940980008530165944942241993370317844284190797033160505083622456241096065488819252965319525859046760192774253766347595108917930613883048111659248990170859284227741443963756462672530773959791349874210384416885221689887291744145598940212104230719454849245396859208392940985765332542952852169221805376711267307626846427145623998843762339610643598468174842461009510537117271650136439891124863303432287300044623203381164950538439728654786272525082724954839495111266095868215142223682650874829000772889380488258104163296685994604739343620732110933839636875217098876961563145530833557529856530933573278226418444595051168874997708849140535834906215922992294923079080801428070192645012740190960937073293979287359456067115192176102310293817287889515181560420912769666082594569378987816142781061409655976824565816410739438677640037404977572557935551980427964466163740734784229705385659605751709751167528954894677569538141301598379032099160949855445251006150015764630929895203925181470139896144700700290027918641042934420996852214094729839185929811264344831566757976083567721597540751809939478575106459809572886478618694045301928881801578015216179955335479203522903865739664935509210779362204837083378924058179573630574925769110501703824088288570454413627513205624793332979337690341572118193419801709827416795205108354627250445821922038969680165238979783545315652345820562567667608651060844722670849717331873653260734924875937942488788410085999535312760392630747025799310936013857519524794678568507291863566312564242584167200259959746768692884578478854784632345342329404523489)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [680629206673653653512000888488504118876172,422943688236885848808833307343416089341596611894695008307373054128,601682327518920226692335575795526558286563968104798422,37548533482592103088029405005318897645955002735711884468253142229814221028,51628868192983614095834008683406347670645431693931302223419626,2792897917423807338945261934827,27748564899480122982871284213553391,28632355569826340673777,297428959602000800630118642,10385792183275919045712803044923635,2545351013635380464046507170038,2265004514635331771659915915425040486930682,3723874771756413842449961326843,10201415859687953944376747136013281606034132127980070410495,48111000214426741709056,2047355393377533741295821723348034494667009,7994098432618692665517612197330011743666622699214740265241,473961158142190139459566009840315586316160410784008550568289409325,2804478461026236852648515915117223338070729992922312537145737436763302841041930123267699937213422492806969861412839659871,232515751555461711555087406307332129997390810425380175667535572158092790634997,340177253525758280159304382759191598220348563789185199945563157609546418264575]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 61472383462332425244326953430426970290391501690961947063395521453166558162024893410118635653857818362338380373626573925348068046353601939049832063503005084987886445210902470855959486127869131941404107640149043126619301803728870835810604088274638340808759180742123518832421151373848037091060873008284865202634777372793606380702535847141021870740298376008070080074346133109870174449798628383344422381948254169819444906838386922630252109406349111393923616365703214575860517475197647293579348407032487916533376158190300880956631571465869879979770814717991150430573536149274692067671699262629469950355737144100821204145533380521017208251090291365283510461435379541654528662365328368502191722345895454681995378327324728891401650477890298903930295668818903006271672626303135223054451759775101152631339975707701126093040173092736679553138176246706591615486493232969621386876220855022448078728192741260068523266653976688818579107004144353669768397161933534507942568211890943770181742726689345164465472989287064091055819380240677495251008590704209709751768047755067974995485001011040573856676924912089605194422826510282469966861243812865433234969482170631670203812681052596817807582172965993114848678309107374472902398056564044445684382872744267041379485726425737158812493769251632022317725976760376055961940631735055954355350902505138420126426254061272873473361943930834417921213889117299887462019773127320142053676642378186792031725812029318732480188173401488792971882684154148418263207698929633198935039668003378845969752292484686170506745582378793915656874334523404545524180428714164795019312851704944771172883146082487718985715144668300692213250167742725565763923766834457722897391681871295452583976632784371941099459477902614720561774418045145027212568229805767572132280980920334247181529847397482616794235190444351613043687195415154326089475321310298786128878707152277443676467417433842917190235886319617478206842821822024535229483716326192903812989613574800137864776258828727656324570973926065279563356999130456650750861607563282816168703214876598562789523347183203057202158721033300198922588826035836304425131018689479113384689120739680537493218720493409832944218344551950057183267577218376069659463668734824052829302906980733981028945120791278341774586405506226155573236684304068033971606689398930030125563034948712136838404000431563231895453985802529976284940542868529052432945661386214973738634466562323308337159196499411317189321610497637005330507736722541527696826811156184095734738734646442679998691698539703789273592328334522187496049877260526979402353654019517505565174235400923548206658094852838790094155419607495723664491051910600862019644965488260867952367722702040366727890937119733243572836360519693072694806066209289512702502049323851516715738714982346699902569745)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51628868192979229590922034587819346843456617662926630582131299,64474616915991932552030775886037523046,374179864452100016884682496188374449571794129405647476,3060342538067312797528396536439,1267796893092868020350610971267,22879518789250362535471986112010884,702421235050549459210682821827943744543488,101211413249,3733769825604958437173826886402,3060338910699450015104030743301,51628868192979229591063596040385833514248820256126794014563236,64474616915991932552066811280126253989,1904747323627250249222281640250541035251096515749448145974234461167026411351088114,6302199408798245140575113398804871981761427156303767444479]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 890647702534387032267988675593058891964379640771399954368991897926139321555316987161871369329360216878746789203411386272306340077770100179432884046790192322289757841337562860768183711679078969768712634099199881243068866341150728855860617678298682594195776914147288771327477848807394104797493136648172531795158073152957662105163179777320793862460911546364689397212306427976804892133071832338682393392543696089743485532539143472412009399193162704025592728606596242725109111651381999581485138377476936842953457383339313898136136413950947548577038122810827859947001961039087891230245801317776517889644116730433997468767428259174290148876517597827933313895783306308671473200424302460770770575585643822785337166120151783021517059592571283639123314114625276262643635313385009282078019302401888400127536436729441357869262854170240434246790875686542293085245401645832371291635521669575978482348474356439028360239026770959616799416889514450908221702265945351601581886772722676489349579061149640931043134135032097400824596657381492880341788319862397886492130798272649143431541835122263724209870756431941295476195295749020596787982323412011120590034685195786530539148596825326020183187282015683763659718530760679724106112339998560087888546804866449475140522852741560960399809235991257023958457775313546963903707623511367426793419420181873233575166567343159708001443418647302949151488227500402389138116434959485691862551404531711933559859406002667955704420232679186023164525097661115111593745842125274309274267241365530668631127987766090441236628558241544087447685267025581448933883451618837653259317794699071254464597703965199025953147887284608726194448929904533065208407641957393595392578814682340300084284928508892990924279944531697038572737993174257577945966432173078467674440142674450951300762635786544939716217282295553115688470247102163214531230864482184387877670901391829113262816133858090121726631774453329894661264358505886116243914015022160886221707042851231216017520389240610699929968400621940934196324363327367272968576036540302764783391387095844595557631326751275071003660922147184172642005285770962030370317141725419620700285507983005460629116709884484190228815453396416570522380606257074518795473805118423345633133789450150855577371797383585984534892121908303239518342427674292979826553852398983642118297106757745016221484035653956336026734553763382787025627130889580361820295349298348076209511649507955231634253737793665414671077088336023572759890333310226430136834040815715063063406952005273571432461015724024756578655309250955059736722700801926519705821886267978972230679519508534486789540544986899738783923119401688227322715470304825655209325899720170762501591818461207599367071321078307769926327546552733407103406001904868788035428781711084525784479590357)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [14184961830556341838473544817621737139723770983,3763492480381300654496773184637,27747505070471215452768294591470719,6302352074338284862173099925023299334304175077874431335755,17526121473371511968435389931461966,30830500659705648536647471449644369,3356914903551169610278838284917500104015131239961598103014349266525560,80426164181598482944836694404403699068,3060338910699450015104030743935,30587111733576772667576096450289027,2060180081139792081243101994372,422936455544323328420519762539482441698020661103779421959190355350,295010370201167567220514199,11463911643961199824184098825793928947787668890,14273173885167586723655541219910561219429801371,261158676040228097951571356,2545351013635380464046507171229,1399403276850732397995098571730966396312992,2416724952245188673366395559329,10201059643148244620927231123787528770004831257386331446695,30506011840789780536686218076003752,4715979712349216369262397148540979587128699835215607240955534583659653596942443108679611961500444325356805629,83086567383552064761830915900772589055]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 206821414244081938729352818664029433598503665313547645680010957126678428026313824120357945111986381518514382927667632918479633255471242969757881084936972703373052521901542696351396360787902612974489590547521239645318535454522812165586042739470943161208299993354720341145899547653155681530312848865166977354356112687104342625952955698497004791730855367934443438027802244019643916679707508275646568764415490279239786664106010409333644842252011540861287386947780309817239952436237665977102190269080237663248154145370988287543451531954899408677760799104183669051868532138518466913569487536261400551786331075958105664652273460560616544924709349459692785434413223247352334390928379800134191915556924845323590614176538632988769451229853921081481568898009010255409546730249375634679834832325035586487671349449653198254553637060245152883200953343004184645637588503364200535591968356903635261721440685495948227789074143820017721159657099174060953847873938030184718942224063610171334518307444122920678935204565697575879334406930869461094801702380443549482979079619120945101157532795435313762305063321616815994554159878960409814943161661880108833622484413100192591000062348981560578036852786029012685842532140994207868303829427982773980299198331410590472074254705650653545434300339907245303951981168994286689030010229449214367720805910417035392922552478426852177645592222568582794801420848541348625100433730777202446747179795215272991201711098543900693927922816924996488988751283891390197450666905073141302466612994540420170401467613335461494290881850266424630254550721161656023390270044269867384862816079908809750270699888998790315461917521559967889634874477475403688421616487348610815777611885669759382694623505689065359398575744301029313664891111780050848373145114502788190575521388157090170054298449111113036618546023816892845429586829106478761917558099209086657198518775766045600159644730777994938696072071766035224680274525670608767355455900407754409582966647750626996010183927411119947356698057369373840406734933678511912677167395014739843788530365324476038021935372927321286758369306024063282167474632091412819202070247511738210360056721263416374136884193293690180572056925574942168126175135948405651401133775425007556200083025204733332187749154917215146857873241662211056815709261588346477943153838819746874310263666308973220371222457305197595139233275570077351962838424153948309646885399839878330406916915625826982789577452623836416024337700168278427273784380262235218042936658390341574113324075316137655963580073708342664973650031930785420978631354456590570874872637251140422524581054717005697280612466775245787450635243727473240143967962800543373997986983477104363294558344091473737333443226403524419087967188421905720111703586389418544727627727386802320120119641067086143296672)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [57370764104584937269866429005568707220218338483782,123321060204446070283443796,2139417916241583265555371269739,2139417916094009312965694856812,680629208458792918860629032864177065434733,165508683246398600224103450845266484851,15603727145812755881460667404894055944850277379959482165039187130747112606699432320655,20852545597960154531184747232239249,9220262493705563235918818559782148963424806142539253849751,769323144888270820998132336124085212323350403089047195,51628868192979229590889348867427267094070137299095901551370077,3525801946881027842268248285026,16950504684325989337025574618731813890298093411,18957914756819601725734960344874457648193478503,18689706917471453396340836186293597398069550952,422943688236885848809769938625137078415328690977470699900550422470,220752967167779723139852478841386948069480029931327433704374210932664632352764,2545504565661251624458265436159]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3288532243901610389546494255835934106809233968931872948414556417465684914814867359769937014292374344011520015394025717241357846746668340576941656708753088292875114524441229030265607075993963961429557988221890013823022440647373727263053383222862712987989736026267037497317543590464629294559244682562086472457388850486639826860497402137514278112323522440674416847810218543676468531649458629656928146907249087944668808708972095333114529922797636321256537344113474246203889019152667620579633939393231128823525776168247788143613012338639251133823873252648249225630965155230402331198040958069611800961209284442399204888397295340224751868775544166638683314332742135869841373967745917781347568517842792136922960208084939311813438752922924280193426287351202999914132632254291411782975439183978059989196103815858862000779044645815742526083298505255473925267329901579804621542369778341595619958898248616922416114790791888823843541024624091063253381153183049732765676318451621708087147284698355281725482185925293245695395076702040152639448412681977790128815301676134666488963158005015913280060114618596788556927677450482619785882296794779453660737062356148534019701956374950515827579716430935214583262782820407040408727072836915733410879243748364681791754399325551786428759640338832355148803140930741289048242619686142600977998651642239267581893723732202818512143585362544827072805437823847460095222214736769462328322473711152811819068587252345703930242294951742336426425054707431316107580319130962084915478144187735183944877237591056835716085587885890991233843808905397279393263270667804152669734651147084888658576858278955163692815196675528120370662256153455712310714931348918264710414604924939841737479618173323514139531219199206175360489357493580215300119537251558940015278085924771992792151845096425839117855742526206972953005245050943962901822452019406586179140315739904137978041783797529161187339227764084210847730002766592618703279433940770969994997209306442036036287571138072303611664019952604082628826031106514520951025426845792103329812274241542130966063105296793500799795406704481427643172432654271004704658216395108318694186680429026079064537673047549211072667398783188276739847767078995226004568770853263287373933493917365173990921608919999435441402981855114458023993479908317983259641664452467893828451091430089616158482240782927274906656542945224255960188696821954392578916368794218181740924604593584256480131675902343125451014794364658798419537694239687852962681894815463192029677532701969939700022074619709723565074879215579540160535659460269955881454608749494625269984737265361224203470501730825385580897681225135955455291519941623093897944041421700359407242534422056848630804467668670206122599729191327439129236809560320941940363501628159524269919384760286235276635841121656)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [77586735117,116061749163933394472017935,15603690088726470322445776804961747808196657908696957009866983130790284247409728430117,2069058369969865420996592393442490105897001,76335859469340692173063290504151600510361574209039740160614443,2519925370409784456711804342242324993776673533198918913441657067445635416423145541,116066324010511268015775821,18689881142043316916834129434092602463393816654,6302352074338284862169109969168367565194108557012368531719,2069142770024421090913625308029947656937737,252580904514252299758393895815964401933,102284042512,460609592719251970575704337,33913218945533364501317733648572692,37929965000122960912661,2139382856949660222580737712406,45676565271552789962203499036864460255866776854811,27499846921161192506847284648677625551674313036273435421549966577021362471,83086567383549648681295303699893723440,49017005377804900813354968882902324617005254725072693169365301,696978715159736629234064565714914112053569,696978715159825760916893113094706848997698,11463263661253036660017036679802449137354023248,3464706970587732451132398661196540995660373599752656257516728312177021,2139420335421424096917827363199,27585275527174011304745961651839361,15603867945376311835668362745325037793165801274913143540951674359497784122304471802268,3464754694036568873450366088035788397837256601456883888217333323440603,27389445932970763478376895140582121431292596895484000444545031222935822840,27499873920600169900472518289767955108208980631269206320846770497021944319]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 401123848007696388638460574868969092652156534030607844369293702961732611436440311981539579546709338353180422904436394220236378965898920006240358563408436869005930949820044931775683516372528376737372011601809501259719651763746122501895964149552906168260091266305570376940613174539796330434752958758426564667947114136500765231752391194537391673349417851777158206364797740502315305862915718028422425804142951615520515183854914926808926254621040460251929615616715899747733138724911200559953750375962351075932419401537249434963884186685728339769322948035779190340994034527454454958023857633713916178739624511604930424051399318486030467254941481560012312132383027086235311165187595695267105508748135881347440485030844085683050393960598199801063755267582847447713223204967693413785787804400710005911179400904772218768027162036650649130230545336068495368531503357638381958672000632771850757236866733241261053845606759740886723479300473528659978937084657187907240727631654666730417693205820537636235333260223198680379380067868421230360799292874337672325074722893888698040004173028554916143471328075069890633675792650917514654115461515350849129363001289770003755544028467678579052689641918563286356188014319953752557720305030842222583148033122279969608159365074021728133627812685110246013898772148499385164350370671122084559720211233654237196410004299788825333488273408180163732574527958894091053285765159002734073079171942627166849933365270185241397590208337459776138983773711590261188347784577878633158162329568041776039486465528515785000293995701512566312177050844833170954393680571700466507716860459314166413799277257342492638908438672498170627330775459113244051404958499893946507638929051612321583309443641130248278304316918110569984399518999192510465080368218377556125556161822811577656183743184745904189975704121298461846356916539865066179280187292192884932424371042789626115762446949630985699149039519292698357774870009131448046778321859420534842515755038048526406460417104414025157497375509012801632196442350268079690106396761757222349081164560035293369578324564407681524199657298313450520524187129859748037613362460743704192538094995880631348350453012363649561894699692371610669934517866753078897105287062442129208573101391507446000569199644061305395340760870864390565561776064126300041059562973710607463819750172007480634909952932915714815455129696879515841362034716710443109184291701869654232170212234749552533824959318572996302125106073173136565803750549898814537687911405460416533201541228725428456362676811577727578109134217443530082037582358043097883234309264139521630825071969679871866419587981128057981749111862286338855282817016520621471202229088074306359599724766973571005366478840229398639011510194645305899639111102919199160200031586557842610198632844203153927343841357317198164843455416397661964080420)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51628990870460250438205775106758804785649970403101886925906475,85080409377227022490488878101558862380,6302352074338284862169109969168379654452304703304115593941,11463263653276045973693378021930485984516514524,149556000185674586806270345478002352866,61149761787264295569414107316995105508,124237675706403592457907448971846387399374423073514,3050435382119944667201675076331,3377251552491285059775043871470,409779651900972723559585819006316407349943275233832126826693665527,3367308141019678094922330284792,46773628212521727094350612532109516405417563529978,848831030239998,149556000185674585773252606979375801088,2139420333945648542224044270352,85080734083956032764054125557593023251,1546306885697102685923231683514585120645910,575682211656531305544965040201552167685648936645974036927744749252322117451815238274337750919738701423575,8578337507392449798404332405243491912222899702710630574542059713844528845869024771982150215279615]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 21062773744103043020903936027018928268279463046049599805914145426399568388183074893879709566918322159365648311222026313067607933494711189626328565498365207490146245315274797039129564072642920584979466607630704070217935146134362592327360951377383223234827536106230220220890576097387652606547530261738583193700228632448288139731636158679761271599003055476011352680851373590169458558356247670499174082641948828251948898346568550584829467082776066806602233717293144668371890043381472162177169501581833464420845459571118664410992321490978904368805776979734146017857144285135547624868026447812487435873387773945515953772449779933807361813011680825203771391033303254296665141953590923700209394261335069191935469052123179212125366212765251252891860795191484568053263551127895098529931719351380903382988482472817611349493476398895845129948265173710432742610548368535030078880960822194907412239687148333690577071743048348217416027648773896882076452191332544633818057359647643444200994376529338300862704866454799413664346386771767578676229866357494871678866155640402583859426799344126333267300837006685517171234901723917121296063608319729299266731228352020680740423225088479630039659847556691121183252539300824123976082512592657515017378592621549153428895206980015517176470569530428368728962963737251726182798895449006605570118457545211381275495860620868316873370335006744227077769153482625097301859085279990461608918809270181103095246067324446124167484417322800434319430808249187188363541278112323548749692711495283349397978281850333664857201702591999583387279457565393331782058322093980682715758650154698494627449720482066316129715546016432165368895456194909604314495832568268650197804957871196797543767600213866686065153981090875506838821193429712772773767501523070248203208765653309166790045847876483776981566644973930657140910800291662458989053980107670498353724706728976510206090555222486791057826779531764514471516344439721563092158500189648806003631035164327512839112850877530126667935819441494341390368836641923654258191192536438765360843753249252923325791182547397444614928255408210303861761211219168589355747065785554834805043392100089432879035501181077237181471769495191692000503766518078785169541052969323212554710166054096950861112694896158989918491528685633212971449026492590959618053157352342610452118912571518441614365097232007018169921578425896880870009786968246104146280669228243237912861920212462026170293500241288261963011525122377564376960472123398306510527360339828160469241837891613328268367032856627491392445547363657311727347092867703696653238548409335154972253645343095647456727835083593822873068487353048911416785292818815556319931654402016897660718905413930494202213300008205543985105327074880438798676448220363622128706528923212005952209893941898755074011928036061653235936726848947056560595731141721562550013)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [769330087199497663839002681783243714117430858158875740,301046291355035431272227941,51628868136104526437646748569949133347459413691060988603049134,3050424506805154581182138688691,1399324177399072154256374399863608008385728,696981373615886674737194277122192337675460,696981373615926292446557195837770306823366,11463938879178625087587184201963984037235827932,6302367048884908524507325270494029837328343025623838663999,78433863720403438731598630887294117185,3724005336778040008708385940803,2822658046391944656296631870788,3464754693032232511969550138875713895073583588853779942932028860966271,424454711453057,20852783344123281672165267714319748,3763492480381300654496773186949,316484041142807164875805017325105420859896026178246652193537575794145519203476341749220513812207460426331820560393727]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3071673723972524586752264392430745179465329376937774311097937493964343661331718703058457684008267456362557854642365937754951262633747502052156563880232463475457371322741987780248106228104898664441829813127187322123386037422721454146635467942832837839134142811367235724933187373944839585769171897126932108848963713569861864285371597943963672981221227746474321369553352123142384438837952336300888610782615229121896520124332940532806851309105357815446233179005291309441707469527649136661181670226235108891965630412851131616944600380369280658228804998757728857441050288230224597506383011628494449026553673153338173340447043740978052285297541044901938575650906274190818043138893984933217016125128536206604405737368680235077529563647104425765271582144469748056383971921368038942637820412631249882349443041534737892634269415318858269139899206563304241612544453231128241366865080776641080016799490096888635365851983391241754497029217411209104625813717795030090888852021643639774613012578758188816310313089613788229564020433493508724480693563959612705936307254433293733908261018541970190926912656900953312385771191290749100133717222351717294175761185754577129622229893913385703079252263058614260992317617215558337938998731773249826246085041399046734388972322542019752309696088304436145759533950328305540192024185396171731567012825997626400447306412214374448667394717257933221109561634737099419327754153805474645287941995275076278660808408149830424095086203508529865546473374623748472545914099992595819477421086733978322354836223117804188158754566667996516170473316580384275596242822533919794454666581663208708892680973569932231843835238005451499990050376874927665682047514787362622274945693424578597533427625299847640901446328088603751901236120088525736567953973225205289984378953504647343170204607687117343171707969221527487916030495239494177638770851476525418374530485710903719211785336194572865881779277847451401630610883240880474737830198628617835235572505521154085998782984468088798106301127706986617501580316014002911993777378189564799144794101608495497732573161914382465161828431592925861629353156151170899676073861955437248284701998798086185920077810909500040943515603896224009003661128407240115357647213709729845679047595698187235540437259452418961600159522707192491859520356221965900369526205406746115332545420320316551885622196863738936283190105818422949223696057334282062155384405604027680836676239412417292840386662283495921508597632730620302348622690792251007099728197218491695061755818719087545874455544108865600888286200781420327585106249290329238133860541435381765473625123182433306500126267044677237847174525848881915345011293343973587661933031786331321472824921785836777450491481015966558343065156130714420657942390758078149114255050696639005506946047412467192466091548196)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93912364160094929667847007053618617421776526943953,2828597056546416338,354084893533908,138858534373998504648913507277388889152270298425045,398071261112144,23041778062449551578873322191333202,30830530399283615123786943664924499,2416724952245188673366395561812,51628868192984711381858666813577850818795246605947456630990789,680622562156435875208280186329252418430920,28883389355890008649945890688214985,422944693161686693874659921256362751609581152905711012814575806417,38771990570236786581352695104796355716217074647981128132732896,287376532375406765173576178054016038670180773959968738,577734891191298949938657565499848944871125845006493670,3477198974897432551,107434812026462976674777473292165992377069836057082031899284703874701915386925397481662463]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 12050968603568707095067423305740322051264796856091657100872610355192741160778369152978126645154411287569316543288738799014011598301520100541675999870450219244647883930649719634646568707183460365973118013771334808010584950858189382912317846793770288004875531006704761489002131237310815842454218879379075899742768420630076023625924022415191048545564047137468597639806526911259925876057687611531014285229536013408551546182606108200560849490515977436861639073002034742768394204960081250190514428331814545286040717858875858151861314791169742022887292696042992526723075364227616519576641671599131644512641317617704851270768836870834334963948542738471950161549828707812046570281222028450003430130313482543504632125681615219412617632347364854144044644406393732722243375566725076842928353524399202842616064745620870766774221756785510492129563078140754886678707515269520190177462073563664739426526819171364127419566553300502502968121716002829408251092737327937708901248913762379398893517089923938947408618520471735997970423041836046679075411076106046255001777572464379244278632786442271125269312736398769507277272758988938279268125417260786825854530398295464840069649893427177430285395063481309098313482778241966121665739903802682777374836207256727623625444844900986340032071224008874271721284957944698175770081472544249933570819600900180931275067318309913629394357188407783356757128648565609655953461336677883647790809628523676330198869770562815064015615573395572599827146944752832838323073258344965934895313726356106388081354986120278958875418517474483280613173053332198923350075998415712069852383846518362453660100782620809712095548512633603881472113054349527967962488855044973250695012360505883504785939709049933758282218112801433511776740310799877159268721123170362843246739754755340178483403472743058004047029458938632662344999289912923105182724072437682159208120878952701970398810884044203421988277722765403801362028408516121330735643636904015513025591935816903003995350274584601191709338902499244336163211586565002312605629040712923156979754559403689181917388634153806489539532345544850329959160859426512533276051452926879787113321673271633071537452036278516085859488002803424955129823817524390768090508184954992808005798566840976858879617379176301141560742299486947489703387004853702642743162011958128788166657817265710430078523600087196980479353815207213597405637765422265457951420498269819777628705529463429651223882486161641811312010781169946547719051691923975174342632179998221933484980729422604551701027138679675804995852596888842224639511302869978022033243029426849291371966476675612656598827963394032625131464204605890910124813748445657404129564361651180748196286877852407296294385488317469968171234470404690602077988807339028018267671503596301831196649672096408970095100955776)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6302352074338954026105794288766827486773296422709251713188,64474616915991933880052187821265791149,295005647204103766478006446,149817031143769685818136293441320017377151467333812,7847227272125741885179029463032809886253693439553363650762,257531455787389685208328395,51628868192983979471210674301911528113442384132726329744468287,1399406601461917563677027888405249493084508,51628990864465170632693206619805743426033395370225283604064735,1399403274254267019805130168737245180865006,1181562072086220215432872176732331752172027,11463911635983641071902566139333074755027347965,6302271249278031119439805394974753498953829725229684500991]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 16559467288965372700107569607550798044390254004588424054706567599418842525882637071729061412043585225247550651406708017958951239388332657310390788401400022867528901086108172861536270252006545701308244310340895245603825896291412163615085630658532392221952595836095590693587435709016154100583031716103516187565343586667963714483544308819050300342462106589089376340053708553482608385974287653674396946514255342422425662513676060631357924782526448792235716987484689393502571670087440781369490897613042700425273621406071503247727707988905621293404829540077866504196002281371742856857618238786469373540247148276108410837485341973953251363276067608088646984707240292433405079495706630354427058603926244422946569389690968279860634889636420401698265170571837334702255866313237407134160371917970346026750574698250114661099925645647434903645186296598568127446643757854593194070283214512494144964413435473825272038303569442281662610578268376753905253442338902874469777748477313326332457890539878013212757188988985731782925613101025451972890058930021569282042526825490222186994749085539075535338067724100318162985256647801547781521392841788477631967836474606335307868894791223594800051724995075549392614112540252920782332752770354392741676057518158801038271428115145343214399899444805110885358598587750293805135843960237519949164503055078495666249080178945099738156918028448266516850618716288054594906881321976377702264728271034849707341024461755423404188588877634762025795527586809753367025102406832172563553297256937812751408857136928352606542514463806983475769203759539229995873704631990633083078632807896300657985224769681845460605219678727633516233456797112768038492686804999886305960380367722795988662645521114406103462882520498464008939988539082051521374603866238153349473490414276353489878165523837233435298737240654432770091604376404113752043151782907307753295928721983892436870773993511621395031796462702112228727924819010422655193078789943573441775217570150384266583964743949559592463731113423129624250379590118568010495933920519804079108768781358024610504598694323646701670413655984345789197181135772474799792319104310351860664876685437767628271200821166089637814132109230529581908859766706661494277505884977109156791041049190723525664172654649309150325299358582292992089421904597475391004123230337142819260394655430664462823888154804251068227943046988869257624197054165510463560192060526639603768748965538986513605857217447660855820915618228040405294147788696166758490533097881675464272859197122818939352308275526298810928240935745506918689764090447399269260824290611873277597263301167500885993405891475392457183190665576871277451946269883611240675208273589103449802494382558739590120401875193187986657551388336201103676165466745515062794111866799202322671597479752601228689445211414439401981)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3060342537476944929570284120693,15879486429818457948312533248408059456838052482,27585315118283906760632952316111492,10385792149421420763507960182352518,409779651655656687152856832687519932988278633398804177634806082206,80426164161795070421714830434681367203,2416724952245188803111183755940,28883389355890008649965688071531186,114096777911,95841594040,6302367048885131537390534626039481573669253081545631738574,149556000185674579722450334825000643280,93912364160086286846059732999845571400438823169017,23042055367062242498177916463361018,1938453072505084509250413354152988680793083,33913218945529822276062633328782334,103894789119]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2150853550535826301960256651553021012264926975709620893079371518792484369063276540378426123862024303300557246611231665439692296475699580273384571968182837060195604733063957078961145659567797704446615108970221508193726090225822408689662383021069798251522205906164529435667233077232308183812276150336681939462686696211600094428733250070275851231544394226944933962170320985647493608916324150478807275182396827534986704667298564729633169859015201457020868044346722245616453852118369939866944003588986378937660812224286824824035744358264429305741553744743392557332213658005146710241687357173933887547615680492807195614296247247563323778998417622360643554080433373205053839545838776821727107930230788193103206962069311363810017230011890390419286520986449043994735264896408998339656779797944371104031862728331812570554778430871644199223587684515208978342000858073300971382853320750310673379168177290302025931391173481150118874365787727357642558405871993665221653154689424212471254118895298622669460372096987279460215514556112055462171535821378421568475989779075143255357682822912704314965873594585515432957231231628818694570702992885447615546501855645993371598797398750568563883518593080585349830891801628078413411430153041293803333337128076113545328792280487780255596817867614723976521053964443137171127152154960397774584127401942669592956693911832275352386474086555305668773809793826024987160223162292665459345411178552297992151314913341466514983429592660607612342883235377323813415295577871687415875572391409693738655910891735259177301805447695494773969619024908425582013983051393104975084158267792493202431614985134988953146896259280756907741009500448113554922706606639257780915967289357593914297241273137409378673292194420990599175740927967552624965733462685166907098184314853419381532979470417730559194947718005607066128002403854743546793645645910209025350541790672946143969665078377374046940384877910668273666960459222320419537384130355295128546796678694525421447142262861488935242227115643877387282531060778122338449560312922186252870563995997336553258268176468917704076588610944863745755494276987197931013543159755760393067680271049472238596013882968816815558057401107948578758318809650772854253106736848928589367015299075851518314226133948239939161430842925205467522451150852081123042559678378497252014895554077864613219375191132569517747463424679279358565407734274830124932270868462205624285778058226803250318091370657978282701122793976907348908914555463683675347309907094329966968167716460594478399410764763117239835031148912807261217138435931003286483481731309435469424227325194383216950507005838894627606532714763892548608313195474755852127248799595788915202262071325744362885841246378656013299646903421254894041805262029671304690699987440914248935287402099168537669781694811968902568)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [302259497341747719458073607,1862103543383396468003066148295125013900302,30830530399284500837729461193288719,77376122936265260881423377,1725642298472486852526138173022080645413411298739942664882637276458311,2179039251644037018878028164424,2965944664629270316634958335198019098248717964603998333769082263448921,310727143257196646513683803,769330087199568442571322236983644095981733470418415056,249905248999749882156299348689385991633,295005647204103766478237138,51628868192983979471368583931301935524030087378106305359293943,5983503195484811017767330104960433156802779534819900927487]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 577086507323422765611162071108680454238599285914110465801423372407487968371344635825834342189197906383864027859119652930184596207196866503588941712514966913159687296159355179694547491043135879632834577369515557993817079667276814166762338895572290847164115699453178520861847156248419267567729198587943262636906327961842214336237029879917087978393960952277806941124828118078579813337335693728449991663594733065108391351875845610619856738548346861508379824836877297382709608050821499764739728369959431094544280745453314299162280860445995136473094587274476558479302606022659674274145836886919614607665948694484712968393421019676420362551374318892818579348742627833708171469596229298380729566017207869327418294017102021973161458914969382728673877307190612560883513805466210734928459870403070921961903731563274700426544348789258350923010577634908064072200667832360117852163270325653786452990263873532715804208556379404091500098585589974398019592119790093886032285190866516064006031030689614386595834278650606509004336764610130259592434381769734235772321037347747053645294691577197917878452167140638110963319300786002759497478559870960984911016126430343683814755313695810307207861239617849368100647663760420330746419427413866194128195949086089193775336915464513405033181629444272537566560279691292991336962527590171730914254805856823753421616500637334523757405695566077048094524418118320745811498781260257730122282034039819610337957702911056866664311075893767741945550780291595262708781309491900857231537546834938371437007110100385189694175145421233948822248550421304304827475881021891618929940399042971306779673480951567859397478921424379990979508190208376878110161618962015468970976165099638595811363436329549001825997013175052021975008132954286104644089875786981080240475398342920604575603554661074151204656807961660956687442174888091359452065137255311834515673344267326259467170781915421674168507924601820636706256569583634645521586156961746369141851927387355537621894933101067664561014768296163044464640215875651413088315722940742141401269279747049261510633944439162969187574802492521620205060421263121813660206762924106524735353458779765293032365406825596964266228016665818262312671767906531503500666339658523033968563507136944819713432209410230677934063802840924479988254508966954392249485381286321105008053817160677276413041678876210029469449022614413943555926963776979551960470250101230206634288726351985281229022820216892827429038639542389338254626903720740081944367087624068404125977411918932635927846220090627275736483140654875195794605535478186328885445668108765062913856796704492758122965321886017882617640387503288001186252001837237027950298768021216727684702932546974257332827486482984406889822499066808831436498355111226410080105339422017444719663946460370106689130525)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [420053980294722,110338682608,16950243347468194056277169904536268709170917106,11463911640635533062263151000957687153673023408,454573966370951908428525489,20121111073482033833213905880100786,1007348135993698094045432646920299457687485,67601989059053925473968234274017361695371667451864,264782796933714012697178074,264782796933714012692951003,506867031149900654233025071716588563605372292864320744419769331711]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 8509239101949595446446763039311953976349289195889496794239728110620920444367254862467991642067202562546688162118255404008936657032836203172379406544518680733927713541959336278094129577685412206640933865944493010991239790768690083095904308457658247255861520067913969350890133409153345698020995873000545530666389449930096226296412777534486247127641301435324702449745186001564876761079470742898550262764989250780157977267824468338612215000119558435230077332784314698582917086514174616136738946577520094667668076126477134840733650154904502929325224939075208703424991367683601106147926777366077793169296994197051510068041575494094232521907989780684625625989631415172753804263698877826941592413268057643270471024646054389180415879935432154772270568007121962939180225052544864326106240643770739066358945592646485751297087568032929985638681559205467594265124607761902716653066380017318137777509473411808951714318185077682185289351072425062035173983775199179698292731604468474827926922246515173746356354903580751054052315280581832615941060296095423545314731805925320777913457294948890908832810216331530269364227177601464301049564703633990859803703459289724109100888309070079536335650320810039010960746707471670024203159036084766636815820380516186080557396405628974904739845211344410579884198456407763992066894009099612361418553709073221405670513485975426067707656854653911234035182272907594147529145734025971140567160460787766016094436545087593556954956048004165452577400961215323137199743399262436676355687293713755862618406145800813928174412543555399197198709753967920215692640428352952322425762085413563104650920003083257696166652286080220890795107063069955347974171969047978370436615056370695799841271016731784645196859319642523607376415787085307122292225740076255362821965705326192460929524259896918462583675826056288797761734194745083753495184390701524151520695133137514525731941243121257182687383533741123258297148390796167907214115219436087494727856644308317398208676437293473091846219076221255478611060850871533668790893197695165814637180814300869693751124726285522778243489757932239442948218935335867090472374018263167691895512854540728811430505404365608916333623011549990642181675466057106294994713807933219482112583266963744851836197450870528783684663970390340808278757105383980348131323835393349899700979574550628666582129433173582869496971871086922753530530708681453674737757001335917861308802575302181296784205334877161972512212383020560813054343054157272398894709100794983326862155579446809571307682465444383723862231759159573926891130532046461522194915879901214298973284818447448586615460027311362112062051824530366674748272292260724672993182792823555961135362952412415842605212311209790986696539705809673961379234263869864403304963573209730621554289836120092593536)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [301058541308290038167744523,2466271569364224108564690808845,109798993934,899408565121039,807049588387856,4576185047931007184,402469307625696,2169104299258444046903465128161,2169104299258371978308670533858,130078820045297199034906254483153017204105137369346,93912364160102240421546496505833957091675002286452,422943688236924759829362084131949426441903467075702664047049748882,6081295530277689520181831168938090688098994089629139349927,5397308514104563894551363308497286872986825144,4100208535433947140316132422074,83086567591527201615814039812686098879,122967301757042010869609690768064786888,8578317124100460965857039888850853412307326612052091178657574168675604610433360159119312135827967]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 57343075486286114687884107463840918114666342427210412827191658298517039652221549947993994803590966747156759303576057702619759285052213928725523376665462994898250681029377050575146207026729492443753485419573557895161145579740777625132457124440826164931957369171905215278658086794098478740095277634687934164851748363089575998262929528523957818085339424197283432479988938119300932892143395775171857846098982341654913982301602618730449600968162219867170233566469147692017373577780537033028429280105637993497725267511691724623221429719861679126133314833149125672357452231679977056113106012486985985190920318032943623062563070483692751384940086334070257686161404084879965103050838939514522170734056515223077832647713488898269359661560577185476568608485026652317327228611867264551758814096688422374090763772842179744760538070220536023450599653361402606805158733819019352144919462239886577153257750204962759688246467390424527067003510532345588701518816099597331182125949098708863798892054736343188433673807079906040934163682494703475319747614047976766796295291386252129552296782408438815791177681859636693732016878569584601996748513049475635876430772610958885118599577935715426933462704932670365133218393354023084744354636227527503546595976761133617563588457840052525053008401654060711117269217374966558524707913267499395717764751922483602238341836507694116725818797763991669600266851130434357688448710701028663993925111942517620856828337075222577578867969598121737945468941671363821803636732992378142061516858093133438506069721648348666196455522969279756582488691554886435120960429251556672296895356446370161930771854911579923581303263489710086731589583929316869270728747088073454499869117593586114008232388245998103351816684466081452844367222524046738604947767024541892856080250299726638938910007434089788570657870075836343330509974866799363385067171089075643855824249020841117569354281421127428075440904496903176852085964009872106496506336458768279755937154755196482623776904468796809002410765941170790060951628664939058379059129191792067112572282900381497062748955973000261728596295372174123602198212235316440824990538932132194912459222301360402427044316811854092546820130027221724892719938799563739549792037915553647108384602459465430761905659636528671805537848631636034167949291876370018803342867673416193380738565761748944995978329857600913480937043121842090530968710901465798575178894212662699522931587231086492759854581151716887252315704872371450687446189957289438217151824501113656126926294900648688165545203892334756889562779006472266111353556966746275560091409112321091441603853281235784087634722375744962355520501543733121404890133793758282492109033869902770622035237941829197987281259407404790937440721381051249076539507483643233458319235223426446561658210360137)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4110067324164306460788136751639,151636549107853998716930333512664040363027692401176,2416724952245188803117626339865,3773352469772257303686535328283,77833928160095490973731118445965121340983763939872,2466271567593336677488573854244,152341183463883870201983526,257529832185680823421383207,2416716485631858346873209139885,3387146615047827863366995227312,19797810808792586513010014195692214,424454711587647,4060585995976298829747197260624,234558322935453017459274578,162183098020252293899331675442768917333,11463911640637642779485141774588254639561552794,1007356780438434680043040468700079680271269,205376111180566860277685835362585949099,15165731897754263514071359048568348540278551474,1856665674654724218732678990119556489032652,696981372074265069188283367048255860519887,422943688236927757734774304672917692199917975942399089476454986745,2297594608190443941398168885119226426977181437515073096971427391656079341362918399]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 925441932643861715114890313818349128276028996149046844278940316746723560717512113402446143983135310690298511718015933499806716179280754862224846769398737195648238494332162423235658797067598494536931227875299010703137793439598043675593164540651213242830440649600619318512704518983434291401415209426080663521787329107288324357497336103964901239622018332280246660216550169643859660887547646784839243810566283791993790393293510666224987149318143508314525367202214295913232930724069479080395603044797214497480225797150845726050445972941143333915150909292976415708650655885623157986459677595940980579384843894009278030378842623476582619250232395829164398020940825722632607243217868898711320138354620080738368944014983937128878429331317910133357888613333500940980206454367008734729004649204186711440622008180114309501842183905828883965818069048969791687369512804421088810095769106849269432768905307492204204818194780174736024626027874040987413078285588293009298051171117058449254200493056235920115762294528594767780272092976018487629262011480106866137879158018688688812226472470317477798641156587778091177276133557085273412479057789882232158735373076324135616319067640168720050482728056056027601945417002336404506718629935552550081483143213302048327594565362659232704722863089337487137009414564015513721935033100398530147758635294005068906672984671980296570958411057573231203399035462201188198217361968063101675803691721894893012147825665258419250200555933285353750758400547055949331924197884093810870680935528557564869410912354089733207623081462935498675768366359757829575770715546250006876220824105212232781743773404447112648306511604483734903272513853399668270111931063589281508766085357170362332601770284099912275221206028970756919300072622228754081530821122145538464346061084028135498358380685138970598882421503838799593036952637489891030683461814786846512697076653963867538006823227409034073759416838539529723378124468941829367498644589607734556151884601148659566598368450017007775827840073556228350685610132049171209971916628610830626434570553525015189513454515575652633880552071695293206036527668752242819017240814696246975715617132975375104038540957697805140573411742647209722155538676253206592360571025130497969948364222450749899654110932079423768708247071541285224130583327793825322015207522981146063479820416556786219508006411305733480129871232016203153094608476104178043234267701200365737842364406407808210415530321249844993914756199795671172662838424901588922321696932316437189898691519886868208846974272599279699505934216053815009163229820653177083601514807941373987097367496052376762184721971837211920792734901923270069363128489281727810389508478886788032041164280286861174927577773459535866242194057524890837654325955281827872316890297809151502203298997205399557687846975239133818348478999935286863917139527483396)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3525801946881099899862286218282,2069153403848387370242970009958240874542123,2069153403848387370241936559944548912084012,3495195780149556273,23041778062448813420871201564537917,2466271567888700792833704244370,18256367490792277119308428443759792,301058541002012278157259983,2069153403848387370242970010011019580159187,890612472100079,673540346662548132909678996045385645057289948230202618,18256347677704362115030810528232704,3723878398533872666537685202178,1328608593064991692510856381143824759665924,19797810807583660693272216629851399,1399403276444767185661079301202090670601563,3333066186584503644,3367348039704012264768180729196,51628868192979229591063573439290787620004677519744913350243728,1399324177399072154256374273745226255971729,310730685608519550513755539,85080733895783101277558023752713385365,4090301396164705704361229628823,3464762926380635490903065796976117724116143039523128849139609922352572,1020756962143786732782204079824804714831474746429027807,918392688332213449552999271835441652472499792808604432417730789960274302828965790573319327160543842842111]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 35871071478421471457874127583886697916396637931558228888633188130374882043912884721164245895426302603401422074447785512843799865411331745874960819116670383841993466204271441958091808940952590380369802213682797957184994266903928085684250463578876897059938263516953380081160942957402361444412472158200204408331946913132976741575117489431389296025482498162437351930060960084551022723168081559228486456736240359667391345977693654532617166430771121198456296801377095538853795725537384628711754640586043004068263935391347563503948486501153188181100319126898120275555171587327617673742275556299355013186395480926277489395001755443374485184533524976203800522603952842880370618438003578322227593501975314005208816475592155231972991092537406586694439151469466023246973718204243628191234754712433449016454351757628851721461640358170258437827757259863213111457262603815519788941649893888677264852277872990295143630753389808894461822942849994851754339941651182245606733033383614194596593725847110083345832584731684792696591243431168941189772588864581401159312734117084595172233303944721313873387901131681647557843984587932472885393763188592023595545345871883286751646173215211457036179572534789044446436844959885730413613252809945120199789568052733642490274678878257519724146037147672499311905996393743593600544373528242691560462146997037785348728990370133699475769337007650754397861878881746172109435668733879065128205184825403408392840077546711976452334584502836057145795248627508423392074103648035967436363153156051892687185880172255084774649364066174279618324111731295998848657312008405857517435973952906506061360551275916793620945210061064888680607242937548488930010477271438826905555355661466844843889193631522466726854510289744167573943113488750230723618395900611210580957060747621168780734249795853750516491300064521658304772809948232202410610197409836669651440331278386568572620584486694067514866164503052473104447255572449601055125744332395615382468017111874085628265107735594443794934008280670445138722164876521741531270783303730157500957221007026679484782232071006780001594209624328332384873502937717594216738180978767502861688750662699717724083728833314042386973861880683364713919437145688090239258207550960359602846180670723397375149528567490416542967227677644123879542920064628602664489338222787226125507773806528095377431284500248448812189720080738664512040980400850396216011476369036034448496403815875242527780045459037083645267620985239616619199505992749786997756994750853136671891528590963841311270858763020021567521368521001802123850803216161307297020150541395935308377365525810313019671319456123464572413134268783048230785966962667902078866733325486667558580338099526537370898481747974900763451657334529206991891783553148883912478375613816883940171539185972667492306126656316409589334988101388165)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [769330087199568458525953033063830519449573553730664109,3763488850061724641895154333358,16949894959476338579253606948398555308694058678,340889143097041,4149729772638447439435330893522,89161413381229870247845996413567709714425190168299,2466271567593336415770979776240,422943688236846915865199797267348404047864637808346998151674246907,205376111180566862639157307173560792833,2416724952245188792127878477577,2466271568626570564582742046474,51628990864465170632764008618077869992177531981857176860931963,22717259502746495952166607808378749,924967223435977522080536971452373565791519641984710531,3050504298417934283138130392985,205376111180566862639157359952266409910,82955777975,2466271567593336398177719072727,3464762926380635565737798445191725877619578662827463039362943309494234,3060342538067312797524101576667,6302367048884908519062808049063549431792457555944055388138,422944693161698677823602758599291639256911051212991006067646445567]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 3012632405408200162321617536792414669960105857072347785635953508162875953044456973475382819298640950533276277146266619446434085014441619728204758095380274855538271424748675664263515223656864552625682862264116176940903362357573294915749879537654802626084223668503002874266159701912916500337251738006783188413410881903703175782738295918448119708388719300284610864136261596998237182700981518882345973706497868562627308232340571593746884098115751337267513463387652337529025037539496160198568026451268867121246710923201880370643561564163366265890713739332883759988466437934092843332421808995818702179580158149369769545170903644602321358928515777856948489924787202362181393093479031225040503486732094240623291462561012009112141554476124998758199629451912116635585648556372667923292412296985635463337779665980106963704979682267887261344492017596523174613647736365949684240202495135898525851381575810121169828500841694640772774481541740455519186425560640914012259172320910279429076863316398788881034454755467359841328851800307140349888384762646741288026611498599666789408695580319256157753819942104671953471964804955231626871064636298609788396552983337320783384942607450351308887633121673441647934248485933389060265633423437572104053712769778805537349741073641417412317806253192606571155685879387435348081636866797141397889033663117005690062475916340732159516288044643023427284695454040015363121516123468989057066756448718127890421780817957764118541883251863524746104239950119212343779509504704918421632353703283060882065297442225522166763366403844497064754385191840031295354521108220630109360080261665769542997847248438089933415355401472919379550667264492960171985535233306789613022622825478164049345428215092979400027127057300385308198810433078947524564198763680359201716936273026107745293453828385069568824999569555001020072464055331426060196183104338810023906139137487944410760646822552763554817171026491801620573662688308412822519468121056969775767470119956870641070291099817345967299318572587856406899758579923886933484678488648866355345327317024327688594271565870307246694699391099592997355067139260453915818994172196983213393612432861146684006590284467927941529527961736913542363065066620480393071431176479467506030130337476600985951338340343511207488108371482168198166260895913317386744185136364736356205751058700338592411909189838863681560986488078066588527064084384326204106008284967219654612765201464147394858406740446607598742692990373681041301679648421928378408889217788652781027133216862287200196306987063473117502425403150342606415232065672675639553101060377742037775388409524000009394201648382553795276111252513254069518848595525440193126541453889910767599863567613024330276303417644219585953580074718453320001065068774915830870262126710359824086234823221292648989472771424935273121374006566008263660)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [302259202013680962824386588,2074566019273499508717020329301094371047457,17525992698588926757256427866863764,116066324010511269089523872,3723874771756413842449961335077,93912364160103570704851598102141889004386887317802,2069121502376488509289034806377946588789037,93912364160103571597277620662815387658065943902586,19797810808792585648195718425262464,2416724952245188772324858182017,3763492480381300652296139323779,4110115690790947402684741466520,696978715322273208257674721511239638989210,3387117599499919468162947168706,24015403015424706445376282373142981,6302352074338864681562216343313126934224977901848864406015]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1689698013540752695932492184551611602460435986042197944248198641355685240434314664149379445089083587814013220862105384649933858892365922213277329126488819592649169946573609293772492120012200189687049816216628326843979563878529988875688723678446168523079055113501344585319245262895622897672721217519906520598123612952688587334544697200957399833211376336583295932678542247315063035581169514011407865320090772191905979992239237784894769950270946148740931022567392028474881545430529372129116272325951631414396251018443933683260616244237597381099420198795885095662561717242814886807864605592910603920709261813220779079666222333412972303774302527778971409022685227808497929244464790178883482834212387532368826235375569871084918543011988510641781023099346493217841917022531637225756410053387603583803942089459840210927983650554382671438044221701188028687399729188646112290388372111407670316352825658696188610798886139130476992843884508174069363045557954443095058626998157861292294068699753671243302207899795626836140347858770393976479975877590689337938060821637670764195536823302928192752724413632855265680175872401387879342592779787175071456686354264458974433545963012597324374346594414606249916409656758482548799961712950049432213531909784669584850548382170335065422212067384837018078086893262023970629941036036909412032194033154994108989925561842845041006042666605105678824409136190782612669709505511086464227807111892724451285723096358621579164018190939046032585019720607385824955910804905740059050172931254155780313829772184661914408392380147611091944912523569527334326467337460396195284189347673686946213983333330253639836229954329527102535518560391188220655063080489804705820104721668018283642099955359516827189884697322315853749467785331813949375252167108492753794298537463950084105123075245125671217390727763174870381024622823045354867259801228362336335206470047992038504265625489538263681156362750294096631115304924364536002779234930551013914482137301840565774588505215323179933231560761295337391402344498065051303554597166156776260456143035512995346438802291515076124791166257867654955523946928796918231558072064029498221922517973841558854261034002901167692502487588846649766033839890649831203682729289508312627933190929577790135784688834694957418372590219019297123934404735263016478409913609455964329572296720312998322304659560971735354560331834097002698461842269709357354735468868063853527357732599794984371158352230665195098975848155736480659621318133083057442517512494708436922480381318340581583817816704259209121642388619778757632744365983865119862326328124296539121379995358166617183100633625020424740135099313989378581879349644716420505371988390907811201801691123840873198144851496305212728858657815460123602174701066233215907949867782717527710613779335054807180927181809441926726081689824271376470761239711941030014668933201816863224)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [105505995266,658865095005653253226147265223776149846537,4149729772638339300267447433761,102285490736,2169104299258281860110059518516,302264220284761710151940677,696981374102783342633197795423546388789863,696981373615817339214514435456319727090281,3477198975971048069,4110115690790947402689037482664,3773388742565441130877428775600,297423793991231607647451825,2436495720376169358435105913524,114095995573,2416730997464582655829437364919,85080409585204574687299987454724553400,3765460127175424697,11463955215390611946575209965689235706370374339,115168033487,22717170371062191611217722778860241,28883389355890008649945890688219858,490423798217427,295010370201160965587352276,3060338910847023991884305283797,2783029452564056233216267926233,696981374021673505213704561492348910582492,3496097431305398786334775851742,11463911640637642779551636237216569129278028512,2416730997464582655835879815906,459410703171527897864092388,85080734004733910303086429944685148903,265992165475120432149838568,19797741478101477428702006565026540,1109322436390870646735111731950,23042055367062242444125924841896687,4017692511425805040,3333066190876326641,2228558066125228055494202833654,696981374102832883206426034821534257527545,2228552016921553701824344242938,2179039252381924855598547614459,17850432057935352464730779750841086,2228535091960079097015898356480,3050424501787640197535750568707,27586246187015568027596031718472455,297424236767143568129866506,30506011840789485118556269551827724,225978171321864623303853025025028176654,17000257576011871537543013962777970577882850659186098334991406502752674850602098440979,3397062224620361103849825516310,257528208475795393709128472,25962752021863400093065536457980697,112484989722,25962752021863400093065538874391323,28884260968450084602456356032756513,2476177510334664025955381099298,307102580020432444074375971,114094816036,3060299007143878265346250652453,499231972637479,3278961418137484073,499224455527211,3723878398533872686328894503724,3525799527848742839138548595503,302259497341747723753044784,3837530919917468465,2416724952245224838518154738482,20852793184773992594556024572427061,20284568798385837750768040214608696,2812787166336308824630218079033,95842712378,297428516934245611226217275,20609364694138969386035817801268030,212691976938703279594927185695593118530,259950487946228248299060036,14020660530683201469256,295005647095979992025807689,93158357835,3333035373681589069,302264220284761723036842831,19797741457550328845133261162462033,6302382014662566931666794547769098085898051282936789547868,124972663165695978151328805160670423974511626730336,57997752392816078764897,1383073712626474829122386872685549561461603,31436747092978616154980,424454709590885,3621331758381480806,2416724951802412871366743079783,27585869787966501295511519565200235,33590215659499603483597242718894961,696981374102783355926363648201103472474994,3050435380791761079498494327669,3367337155829698741366789127030,27747505070471805856702433655044983,3387121226720118195213126384504,420056664554362,3441161375343197051,85080734004733915026515883283406928765,83085512698258724226919848406745398144,317619544443756509734549702879207750271776113807605778405478906773,51026413632771249445093067145551047580473819515984963480730524,411053227160635622212385693,3050424501049680358193553357727,22717170371064847978428319687916450,111411968931,4233834503991016356,22717170371062191395060335170436006,3050435385071369669202605423529,302263924956459640847973291,412262596206557360050551724,3773381483992360453135567829934,4486062474621893551,2466271564641623431916010224560,1238070616704713794514612796342,3050424501049698376993330576311,24989077542822864908524257444412344,4485992093530995641,90986728831200710692068980673379477735669957802948,3763488851094742327615075269575,297423793991231611942419400,111410461641,25962722349988821413427617305770956,102284442573,388084079814264776556428238,3773381488715303467134850055119,4594091650541501393,2466271562870555819464691694546,295005646843743204361780180,424454707362773,3495204576242580439,170824946281589230486693144432005266394,2436561006207351335564747029470,261155133526665655663475679,3477198968454855648,19960307793080851865634168985762785,771865216302050,696981374102783342633197795423551758416867,10385831787686507598857894107954151,277818063068333778743005314008912378859,253228318989209750445144801313756429299,301056916859651531376606197,4630261200081402870,2545513033604531327951301164031]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 17169931059605860346850329495437836745478996334580537469887125771582656262187857958639948097378123067032480026952421318658866474076557206164442622084671784323047861756256149650127167264329513299197345110916145877819024736132280241299951170283910614330558677403538563191276926118023836432875518140966771041852290814680597538950277591855142744609322683469475236805583801360911792778821527523177438692887464067019576092230362721696676610976956696834490868461532867094466534909342297175846234174652144777766340014055908423062232537054672644165472418101954548147525247789373163525655974144427901769789547911216071566386179262941242364918567748979912905336056721518931698234239128356797538951786840066376078165747548580872899600742326492845409044887838467117099368622053462019891264368943567630452177976875487789536801447362372690472642118056536077498082385025661579657678983721813828794656972257528608217829228774862621552372063609667461642827866041247555370585088250653685574448154151261761634133446713769134275560251204005502945643094437165032809846255179519662101901430418327266077351302961693464988768583585786813749412256268014160567404040993598239844481762770323854253934747993854948234573386112992360709232031974182863954658705269176505101994546724845643959783988059143026403823383374936414507759355718841528943960632906435423621557944962548992327120094062189709679201753935719035394442652878083208494364616435160897863481715424291630498638973841255002698999837249959492514637108634732322508253282941302930990726646459203641847611339517596087489181544733290568076298701114984170292482675172739527154828616696095109987232901860896316163825823561253676377541651545766477598220110982907706450220077300167853509101724355579809158227279270366918214102772935816072627475610048424000790394040688607672337289552904637547236582864132426268520412157837051252062591239293521901628732062606351462501071978913358107367199420888558871548690824673170267064473886613056297345563494782207364063925436354634917212573315822948648215761725823014432240435545597495418797275364501617647464770671942772135874856025760545313047595974141911273963146297904749456696901119650211216665585773534923358070651188921316562953065285819334851111575781085183959385070332476649204275506735755107315159008687753239037546902352156633552798116543645892106099522443864841648384798282296801332885667971428061089576291179056400305423130156799996751707674176808978611482965481009760700093392147520396329187475583338812404858897590924001298451849179754376396268163546959538195836641240239671939197130432213835073085474892705476721891877559704802909038232160129990978578583284953244550580950265170465930916073192683598396379742603874414576976968801698768256397070310571245212866916354663196290971743093061661636196187206758948392378742360733711348225437930547620708972469285637809735079346398462282829316693147985636354639730821304233259923687447551232059298701103547095093856952736177129895649212478851188068786111920634703256739854718138978569745074719500469648610129654768691390974271217618282761939200097728280482148886006621544666938856869423717263377442006841704388510980772013728114508388588878614851250343254539530938923021808227985738816008583363796579989180016951411285439165828994162765733905111392389930793893116090942205286550367281339902147800808930629445191937822205)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [85080571874225819489404729243267120148,310729504278554814617762939,2436492093598800619552056556668,2069001871613152124565949701737520034364636,93912363985819840081603985414631391675513892912353,85080734133473633892297092431633595622,3441161349841501415,3773396000105323967916475694341,5709671415985549592410876069136312848424025352,9220139765931151840658816836302365411592939800170072915214,37931045989392084647184,93912542696716301716817664283092599438683677539607,85080734143412217483144067690113285400,265994379336696616186166553,3367319021352090692770685664539,3179184781838709303914417503516,33913100087572523981766689873870109,93911115253029593285142105664287126629510491553064,272026167465023316925660460,11463808192138507096886420870692049412880874819,422943688359542372262736417488245078317608778905176213055558040954,15741031743762769914179833382976891,631625222361400860412625312357990850510204,31731876996959236308350,560818309381503,552017921392000,551978998250882,560818310430083,552017922440580,38655737221,2720490848776895880,2178948572909253846278617251211,3441066791841643917,265984932693971523392585106,2792548443888696725,2792548452478631320,290177175949918911478545819,297422908439403290253016476,261155133526670053709987229,261155133346521670568656286,261155133526670056931212703,222465965343991384744148384,261151591571659518334746017,393639659978147,3332778084201676198,3332782485469412777,393668919442858,393664624475563,3224940212033043884,3332927621004803503,2684330109825727922,3332782485469937075,3333057389415513524,2684259734639099319,2684468648290827705,223660869926533203548224958,3332804476238839233,3332927624226028995,3332927624226487750,3332782482248187336,3332927621541674443,3332927621541150157,3332927617783053776,3332927621542067667,3332995816763440596,3332804475701968343,3332804476239756762,3332927624225504733,3332927621004279264,3332927624226422243,543220754496996,297431763849446150641565157,2436561009454086264559340502504,280501489100014571170840041,280502669871779273676963306,310731423748648021931376109,35421513844136748563952,37487801487529836527091,310731423748648028373827062,4215815705018678775,3909388385118862842,3909388382434508284,3909388385120435711]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 14014442695937173352093536027780105750817852950150524617142734822043528546260096795494590374013821555262429603102895139623599106630177249048338603784977545167162913442333359606837552066692878361644820131596892360069002343351840337709638195105096872781815928029403299559426748321579519236722911985107648491302510347730938480202350651325096857267015649229248216414186292040630902940396683375862302665266391742119178562671746242287685854044322060038942334766192815803733885885332361740045415961907451579515860517148663653972664439946250380073166518446094519854436341496359614922124520677936030261615677307041485892282356056950525935017998895398568293463817897430290648200950859504283177134612406551207820961599111600039748958623607615811470191460021959253626495308756012504340906898154947286307898863501086288136534699472990635831385306921920000303390454792150844934668029676312335742105676877514738570207990317965152123674163641819363338435844974570973426397077178109064382818063117755096350186045507565301114200755749157638011344096751967632007877544863659319230269682718123714773781850526679025360039718358842362300816482721835498397981607986837283699243810246540345454575093991649885259749511852760145809763929931631639057587996584849587266231695405970484308983414095506270281392938683780089998324600211663199585198542320585276262634333769227612522259253859757522333457082348649199708161446341698281991225237358910061788803865567126272434036298564823506924116659222583246095072042345172853123031928367230698874899632325148270293838291503927940850180865850977898273681824872995321234926116398908816795429953988411543171781100373165566790427165797447733890336305573859884036715520548417562503891437045515178200252594457271106958126623559105317484318672674512729189020547383560262695372696168520774808966574026447528553202819616319998260061585613933389752410195014028239083035357135419513805393359142765855173740710799584052702439464156654500727919013118628288908605004998275901220071041539530114397293262226925792100449449903365307472355780969550488724138747909787199305574763776764468124441724712619540361835549395319569403096427038212535255503682361991901678202623656980778122504023889180390109612373387982257952156105271960126975220399710331262497378763495742550905927428775905083665018960697298019270923870616015769124765254267644689254589706651944578163745629390589340560136339036269937777693570853098040639273194594633086919682628045138430730711850483943232584778149744586013816445992560973078522402254375680516396468660924368488221357866366517140045393083893760923307025213310464428569359241469220504636886387811349080028330028064553626758925239753058839786644150241304640069189943162425443061864023290708676762855464782863541367654616770404621336376168267664051578187433021892222457052438298258735377697182242230182818367496038385975264574524380596249479304367528808265812663370455769619267862841197823602105560199784848219159054951059119181490518809771629772020171427445723826428096651772722095454069488836794455113395025871269884282829042375876683242555347044170)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3909388381899210242,3909388385120828933,3909388381897637383,3909335605878341130,3909335602118278669,3909335605877947920,3909313611885723155,3909313615108521494,3909388382436081177,3909388378676411932,3909313615106948639,3909335605876375074,3909335605339504165,4630190857376513574,4630177661089496615,3909388385120894506,32025277278949947915820,4450046872281366061,4017688096197525038,3909388382436474417,2436560992923785840925771284019,2468130936211652150,4341929662417747512,4197862859295964730,3909335605341077051,3909309213839212094,2416724952242900697401803423297,3549021244724887108,4341982445418331718,3765220415117737545,3549265336306253387,3765328172625968717,3765328167257259599,3585294136009571920,4161763713665482321,295005056800169633320156754,295005647204097173703245395,21253189493386390715989,21253189493394981174871,20852456486847069137667561306668635,3765455728054517340,3765446930887622237,3765328172626099806,297427631382417280946880095,280502669871783687829601888,297428514592096689406623332,297428516934219210062249573,297428516934245598341316198,268413411711666180753931879,268409573888082166671752808,302259497161586142177214057,28042438072833595489898,229722176592764179304955501,229723652944902799149252206,262354761052221473750302323,180149428415662013641703031,180151495297745374243896954,180151495297745367801314941,262354761052225871796813442,35420937313007109979781,262351219097215336421572234,4143749286165003916,22286297262105249496719,295010370147111172987043472,285338963446048150155312785,261158675986180504375541394,2684468656880762516,2684330103383277206,2684437861965250200,2684437870555184794,921985761166296310769355291716385393406218454688513691,22876593072465029021342,285338963446061344294846111,265987294922175630145371808,265991427100947726281359009,265991426992848141084933794,280497946928765282983100067,280497946928769681029611172,238187018189007069913595559,4143749314888056488,302263924956694953518251689,199496669594856058086801068,4215745327683518125,4143678937552436910,20810305385084497084082,180151495297674999057137333,268414002007485336626478774,302264220284744117965897399,227301668694507496554774200,265991427100947728428842681,37487225026768942120636,543190959210174,543181831356096,543220756659905,543190958161603,4630243625345498820,4450046854564626117,4630243638230400710,2720363305428074185,2720497454436597451,2720497445846662861,2720490857366830800,490422724476625,37928757881468377677525,393668919639766,393640733785816,4629964325499453147,4630261200082452189,4630230413756874463,37930739474106956168930,4630120480041352931,4630120477893869284,4630230413755825894,295005647204097169408278247,295005647204066383082700520,282922587888613968110075625,290176585581998174660509420,4197618754828648175,4197862859294916337,4197814501990743794,4341982445417283316,4594091648930758390,4594162026265919224,4233830075610840825,4197744124655582970,3008763006370987772,3765455743086903037,3549265338453868287,261142145667614917404671746,261158971133843769156976389,295009779743183624014020358,295010370147080373776563975,295010370147111160102141704,280502669871783671723474697,268414002115584923433713418,2436527147429352313869361102606,170823648118224771208173951983945498386,4143749314887597843,354068514881301,354068514750231,354068516060952,354050261139226,354059924815644,490425408831261,354059924946718,2972668238117486368,2972734208815152930,3188867411731562276,1862037131187233827845021941542,2612389060799119144,2612389069389053738,2612389069389578028,2612397866555948846,2179035627817282466891573247794,4450046867449528115,4017421998009040694,4017527552736051001,4017527551125307195,4017657310945820476,4017527552735919935,490433461894976,4629964325499453251,3440890868370456388,3441066791841513286,2684330109825859401,2684468656881680203,2684437870556102477,3909557724138585934,146294192876287137892548433,261151591535423987359956820,3332804475702493015,2139382853850444941248200195930,3332804472480743261,464018068881247,464018068946785,2416724934534098376052332740451,464046254800740,2792429696632897382,2792548452479614825,2792555049549381483,464033369898860,3657351731121373038,464016995139440,2139353837858769817989548883828,2720497454437580662,3549128999012024184,4197788097068679033,3549265338453737339,3549128999011893117,464046254604158,2684468648290959232,2684437855522799490,2684437861965381508,2792559461285117829,4233759726461861766,2468265085220175752,2416724952245134482804092714891,162183341369548619873234062012713746318,20284588632009403533236806792134547,20852733676595869260715104105381783,17525824338742403137670774732373915,37929946884537971359646,2139353836087882364922662502306,2179001769039914213052313911204,1584744609229799866261507424168,2139353836087882386913431928748,2476107382895605861988705386416,27748544996928303738858237084254130,2416724952245134482810535296949,2416724949291601789586925961145,2416724949291601789580483510205,3495186971437514686,19797810764052737637143575703207877,19797721638414538187836922396950472,11463911640635532784935565915326435822456192970,2416681416746295122141503569871,295005055755162975554781139,17850105165593651486630907985805270,17525586639744207581432815928754136,265991426884744137440903130,18012958763662678334740471512711134,2069047730222722469430040833392842283859936,295005647204031174551420897,2416724942208484410853129732069,2416724952244017590109391306728,1328608593064744083942994428615551192678380,295010370147078157573046254,2416681416746259066951373701107,1862077021163912119574709813238,2416686261895963871054996062201,2545513027847435536416636583931,2436561002369383513182115217407]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 3399359970063953056960841915508492841633912437365054837708823303577551786260288549041168494707956075225765728475278181434877591186695215804577101640312971050294662955195410851377907986400135047339588332405467353339204200300220656598313942430529623438961918843227169335212167915402585245898991505274990777749391217315154793566994549590625421534377843695215286707864496895284463966352897081162076668712049267644175658119208462871791010149487749650484786774544721309804223606729484770740867532247892333177188599143766250123622076258956546749999606313573082263039359071852413541308029868555662704535441714250951784478825778230048602118732970926994764936687363793169878183167360788968663385930021745278165286419908923787643808524339310942893683213556732906752336065476161403530248175353212523178699311512402867749798076217214433844211142365865813589328615845977032547216834007145299868614011598727472399914525097235832186449880659442427453026452560196699416254427766852964619916474108921853686515537737183895168605230157398163196785096563339211584124942752531809667910091259552543790769220741487934643566423998160825540314171182401337966265940880492571818891013451991485560546305224352323520333520984864850343193358220090989603058542783119714232669499366617257468759391018483976507664490110410685469401153187860425776934098823335697825489004998717058361997808111968217334733542186586533799244924964469680005595094066150666476357598716514564296493425948237333016331857379237564810829702161613036573129167965813738178700115049526411414885797515942304211265997193131125946039150915531635521787891801628693622720523039001155651232343159536689566177852570575701670976191058553283793530346691204317635265509337024270308293068679676871034682053785703355877798161369945784583230916279252889548498675533371146214078895899337420458193738814814842011449606826613335732916578606277055659478731334123203891187994429603731058698804027566866794360702257602653113496939362183630887094472814864352654065110095570394212198871355658969578494533891876106946636099492577151457169626370388512466401010770427376547557051006492275925278645547459998469249070285618421323153874862430512273621887741848232707079612915462897586335130464107681722204688828069211229520591759699337092999145413122344889708865802645596120580800241766023572809814442160421706922483696375639009443387032655984365199448369038896916970995228981013310273615753454929269623467414486974420507869207737768018138155403119259288685988783815212599335799919375173601187152788664040310985766238755559870277920372274480219842603839848652834270199062174699405043555594905642163179494352950303057353758756938706115194502973966607175169313821306960476097469237020201145075757737691117798729891371092290410071901360005635517898313867130601360950833649588285391118776409375423585524664032229813132058523613567144562014283176001767830179894127670110067278761701198913734383920927741967180976466371275214012983287230413451223814399872289828122758895043571897049620812183119487860272706615026249705238793881289933118172840825178291219276562110880569238527547332421999105699708350748073626973179699673378455084052478744757629362074478520101375561964910749244874061774435863597916242056522121947173444203031672502386377398658377135086684879326251469451831598799876206324267276042589950543327386009961638467671234069996456590451119762941662421257162348939850017675891426290008731806363907962333494686128873414050984486673674107822120771170880805024492932699798522986044283008873837565488426311525692759437035365912353918381399106231679349911783000186838504486225308370465690675292914506600419734477193415988625620506714793887311546171290062823422)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [19797553283410212145533612601917442,2416724952244882281224959967237,2416674169685748320179273351176,295005647204097173703245833,67599803537030455019801623706543505134179259662346,27586166844002296904693072131670027,212691976284966962229045864131069919245,2416686261010268033105864048656,20852793179936813270069518511357971,20284271680684641729527246727594006,295005647204066383082700823,295005647095979992025808920,9318342218550376225633080330231183078467846358991232712757,2178925603023046852387976134712,6302382014662566931640207066522772163902247858790628343870,302264220284638547669565504,2792563836246081602,2060145019929569753386556735556,295010369786686834901401670,2179001769038923253998324432970,76335859454376375793068194008977605222784437384943333607882875,222464193483646423903518848,1822441187801892629188895850628,17850382491972025447957626547486854,2436561006207351333363304022151,19960307793080851865634154219389064,3495186971437645961,20609364684466381912979377129996428,27585552825742073468294968369889422,499224182964367,499231700074640,178933714176238056809185429,28632265462632775565463,3801394362704347288,170824946261778560422121045593751961756,2416724951359438565693344071839,2436488465935195234675234455714,310729504278543811982147747,229723652836627264710787237,37930739474106957217960,93912363985819841704285890225739573287372460802217,178938879895126626464972976,16949764269774275349027723883885242918503104694,78928225460211330140692111434107177281543188791485,769319856152464529212806215403264636294102349198803152,146294192876287140845895889,422943688236930749428804218109733569729647468976178924888009752837,15741031743757899559373601225588999,769330085771836143241510062245651229965751567963013387,12692512971774623498512,3050428136091370625695795527953,280494994891047207565017364,696981374021465526447269196410940669346070,1399398616682231277694287886417057651769631,178938879895153008301588770,1399400617989053014747684517118409181282596,287123632921345234632557280014118961448,93912363985819841704285885389593572971086733033771,17858051731749663424812,1743213024845627018571385028909,2297877869817809644562529141038,696981374102832854189254092314735495233842,2436488465935303510184976662835,51628868192951457848227733868247040953844672645352530662834485,32765381086824289354039,2297853680232361989286585975101,2476146073245118958431822561598,30911303466232076759022496683540799,2436495719490221000041488466240,3495186971437449538,83086567294417965409935994138600816967,3723878398533872666537954623816,658843160796413394036049455066421544763726,993831348713937210406856306871123574883553318611075410,411052636774753270960898389,3773396000105323967912179679574,4100204916478988746560422625628,9817835181057098257368820416790877,22876214721708959875422,3733767402735228284338795856223,227291336896332418174042464,4143678938357743969,27747534806420633621568619306336610,2416724934534026386634189980005,1584742189164767547331895411049,295002104780443966178607467,1399403276688473089716545638014675718127990,2476164204180808078082501853559,229723062540948864044319096,1822441188097977388658890391929,1399324179427639968272745837842076774580605,1399324177723630321994877595137250693890438,4143749315692904839,4143749315693363592,2297894797731898208273553441162,1399403276444767209842400283226794827334030,15433313596275166649902884068547976766140858769,664309612308520435584188337802003962610067,19960307793079966421883437695451542,229723651251289825521582487,27585225980556744479288755055542681,2436495720374529804071376503195,21990266517249118486943,739398533800868695089284438952138938002744841682436578,1328608593064120056980893014450452427325925,3723878398829110705295391998438,27610301862149622757958387854390258326196348542164292298569153997226787327]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 16860886115978690935173324982583882145550732200758762108497734400286331508456436804409979612233826936494873691188808503738599014197626609041647308815983749509111202669363914395610793448975671146221372688876989729778741197945751942141928490797123967957251458092029170838199234624111124073276631633133795534121649421065317137121321725361162333762812528467597197627494722318021385026954838764221496899390795640743920268669121600002184831709480308957954735383631104860669269278248915955907762032826939441110737530535816284692812215110185534334254264577428867477155351651099811512479721583479087784925939857380521082695889742063551231426280832310235468114453371316967575486931016675409352407746328288377171343174711434899608332134024851502607409369182552449426452841156656168233091488425309370993069231420892002942437037085582879238530166919446415232432247520473938330075426355140127050955953989815297466965412350649402889406824144607115078113927608002845415632208718787270679380559116107682970051136066476684807069521807175603690706540791108312051223405084530561748789371405654739516700925371315658362999306586009187605799811090499595287867860626583432920616640798635475815029605367247297268544115087763923282841421894990528787737349376738822545139677027241711138871834216856278061587762242879963257674214759590058702912600793388706082214602956964706039955280883580711634731421466916901710334686923684523687102954089964311599547711090218445898754408601840470704661829641323305966479935289229030264244878129091110822680057721951478267573510277841917607244509590518407902979697188893328894155979139929719440567832826705476122535206977119423241916472267256960380757911941773795281183232369438459581341699798157815997634747095138840089814003457300098292591580006776036446916115901949919066012621381514681012506250224951094830781140940773312144475230728741196181583181809701070502000989254341109643094915964431525894859846460200842731500883464235773381339806915301600951263518625765308156491022721898497248723170883339760949381342509202673729270937537339896038614605492031692687190923022542899206684032041628596941435681331068083679186024650452936396741000473359859981583809371065871449353436821413214807814321553651129751944713656918060545376122440014285771008499220612967191284070199905846820804201415112833063850651361480537110907811924278233061807912729601890758884072229189250075985419845467977416073987436544533591076427474591564604182727619029208727741262554880282099357837657764941963143165621755750020607287033398302720861604834783759067250367547361329509752105366817602444266859184972894246733370955810651650607235470388237232147817242753122035099798709701445607045369106033101614515647153622895083414965332981351405580556068262636131921554411000102740544993725230776943507223307554493649051307667124960626829780857501876395130979619114847622507226378083275140296055535162103851509642234244465680054708225012135036676574002991733201394635738139670987903576020083928830543166503123058358391561501245084426706567553567398115203982287070609786713522996326658077779671677572035974417463761055794148195756710483142418532288414010596334942365542189105458437224506970999294)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [186106929581523758402573218820060299814,51629015384394920880800904835240849659341643351991911919829607,162183666086067494461052262340845552234,2416724952245134482810535166571,2476107382895786019169014334060,28558900489821458297993273677759087,162181069323653822501738660442126860912,4017630907097399922,3367337155829680722555200914035,83086648750887061778014614281056698997,302259497341694917129945730,1399404607620221025763011902310907373470341,696981371668507914212095915235015677461127,17525824338742402254932262418924168,17525824338742402290994052840800906,9411969098237933552444262029509263,1904774467147092549498019890520092354704716723740148246604417802577624228780982976,411425558658653697353113186724488853778923202443945894786107065035,28383270453544959392045370002221360758118613922485867309027824872201175775,85080734143388035129756943588486955752,3525852721765523714295677993705,33588938105379061547684676461806318,3723874771756071542481411687155,730376679822069122651361713380866495442295075422094079,30506576346283102458340553564766977,6646319050536228330967472233524972126953423620,225986365603534356059242272708207723271,20365738084727934642526362521584397,135411646656250855805174544,16771162278956257936600133271611573129131606804,1399409924694671437947705007212609696449303,27586226269962689786492989234660121,37487999839433660842779,85080733965124669472608123210735698718,2047364698541441415172483214561370580337439,22717259502745167768594296716542753,2476107382895605932360134902566,411425156384608412844251565995697758200306831057510386230772548415,5069032782589228113329201639762859045157948541891077306736767511741258,154207973454220345769932947077741691723,3801394362704544589,3367337155829680722567013483346,27666840931363369238741330288362330,22717259502747676525808113498768223,4209126706414113260082641126241,3723878398533872659940615439202,297428516934245581159383907,12489756810135183386921075174640556601319768932,27666078314353346804657633293386598,18662055284854800346314670873035623,3535697001172492439953294377832,226643515635068917960173078364897035118,295005647204066358923510639,412281633246441428307821427,1594617904185199455257750324089,27586166850049729907865421857047420,2254115479218380344058934179859904699450241,85080734113695608074202036423965164419,680645161547690053823503300002206146249606,46773449817457150202288278379852742648458239722376,4197792511221351305,295005647204066358923510666,22717170354137377494408116400964491,85080734143412213646149192186953712524,268413411711419864377475982,2436561008569110857401629295504,19797771187452755993788938393895827,85080571874225821260364224518276400022,2198842668740582103307725357976,10142403234181880543196274068439961,3763492480381030438517520352154,12489626073905434418811986734981910620633973665,1399404607620290362498306912395145483273126,1238062154223976492112805774248,37488234042038050112429,3723878398533872664338930385839,109798605744,48257871521897435513777,294990297495149102683177909,269611267430957639738999734,17858051731750469157816,14273266467229236316095108968782006500115366848,2198842668593530680430647591875,295010370147080357133566916,279293744052100872827847622,483588923893469157390238663,658858449109192012627230972971320489034697,413466503827186209398768589,17525586564783575389440736481788882,2476146056419796701823042995156,261157199273657172350485462,297427631166020182354904023,17526062069169126805863081129034713,108161826652748177763910803146878664755153665835994,295005646555306118412518365,1198469832893439347130444301286,222465965307826231103472615,222465965307936169381315560,297431760966810302519428073,8631865033630675902502948281009372274951724338316032230381,2476148492572767922982004540398,1822462939316628268801447445489,3367337156567640561909209121778,372361697398332771928032247,20609364718319846384900139555505145,3060328026824866253734226314234,2139382853850444910465632715773,2179001770810963784704763773950,297422907826676220648244223]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 36769583658482320442298018492176337307888487739529845522200021362928208114773329933318012022958414134827348167350300496656307845354524914206235020889671342458197555322037154677510684374323251604253672714021022289420160083534468681236395670036683998265807465120658425330003895588228531656708056976241840887019673509488754781127504688298047115877428272602180536614971813066617845691640670553608765739187493206425387062297436145181185658461601515154483859985914647091512274774360784010521374862606945695519361227945816906907727814828815667876040516622197888244163688490557213210885690867747229521533287187140386049958482525143854703644141715853452262289775644030370709859659324370562021963223654793576684741749705871141309888070882029586049477819589174006019608479335004999873815038634714939225381057654910670787267802105637379983560891589488117202932857717085370902338243588583152762854112471331603916054048963015862225411707837089269308088738243627937316827473868744198070903673123534387864024278638453391377471734127836575759673155484311949907590084945282040108626043799269592498371278665002038136198002955324500842302076149299741521488532931802850608274271816634176943857726471272976285644809205076991509396321393581705224401496919367110718227425549315080913769926615180720160558779175743254960831279853797321189834227122926588638933313415232771012667917367641659539926164821638869884776566744169799366770883655320362012370800170209227609373613965376941237755139582971778594817214983297020931315598556664743952117034757730106669611008571473345284471706728105792480756170274081122104211897846414951569929545725303912326191144095936477337768086362473482700889446103949872434733390123648459747643556063686443546964721325786514688325958302019719384675719705496481828256842244780510580736465712975812017009511554290622714830143667398974922285289389073275086675903251330083684950732328309759405051675982773403368055728910672774547948917214246270674851678947693778421584716242793302142601855819931119332167073683603469391347820812206548511121136266546088035145371223808220808439684801735877626914317998157476968239894707890070603632627218630519084610681410980193415083689854826798670585990893569775833897981258940468314542511030482623320897979355378784404444812578518209936723327968875743974564046580370474345234517093711965853855230712699372384296470742250468840979587520112082897524806682520753586822290770050499198279234446681406003934204924965273835954974180477703273296807707856152954195152119204482508276758355280572114983240222260148583499268861453888686904033163119624888525764247649813211001959939272343695567845915595157283697092635336594960345843400854615012470330893267616888796914343583713450918051451854265658910201986241168409972250368520366840022848786595545594300039181163999709357496033195771721453167309509842284350128899144280524370928863631285012704710954896573310743097983013051554733769981546564145885513560779824537293631250713947136324043318405015078875966596800628988755249927856544477129390813539355619938533364309074134824129823242442160291541678398082701340929786516484680981560022963335665841753770308098817083999636406824414075675852842333680716247443316529690157601320814389348073697252814029326819695933174088940697787192696815124084969986)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [95841207310,3050432971794649084212494353429,411049094909814719541855257,15165508590763737024715908642845736852534346790,9220262493704269318949143509795236364555860049339240694838,164426604124689724598928445,2179001770810855546576270410815,631628548027845799785976246170498867283011,163509973098040259173447190696933770309,295005646555328109182862407,21990050276291109504077,1328615901547051387105336537486955838850136,1128510921842445322150570726809426940041349713850156126,222468621566915249094476898,20040209228123913803565399005611108,302259201581102276361798757,12982178321207768497608947883983974,2416720111080502885773590807661,10385554469774746913759484200141937,19797949462913132638095028219298932,152341183373805277363192949,1128509460162402029659407537989890330717951133055861886,19797493736543510870957134248166530,297431761831516819572933763,2416724952244017590109391307908,1938332112757507695987235897568340033553543,261149819278920614754927754,75533689641223338574452301962986013579072292166702756797105296,769330087199426843231781993221871402286668986116785297,2139353837858517616410416137362,294990297495166695943881878,294995610373648098765587607,162183341072366834244480053364386579609,21252829110860616877213,21252378744308864074914,294995610409676895247680675,19797493813922585754606770072765604,32762966897912428905637,17858051731752616772774,122116118323045631728436391,265994378291641585813439656,454574557099129827499984041,19797810698762625981898835555697836,2416724952243603287535537374383,2416724951357637125835953292464,294995610589820880879371446,261148048643691121528816823,302259201400945096052851896,302263924686373405579429049,297417890312371743125816506,295010367804962257611539643,222464489568375107572483260,19797493857447309551714975467619517,2416724942208574502624268403909,222464193483615637577942214,411049685205625083615921351,413470488504063318486107336,194655505881982355378160841,454574999820961199659205834,227304324845382561886454987,215201488548504149936587980,19797493857449670734956410289702093,2545458626037546579953897391310,3367319021352054646369669498063,3763492480381408751883483235536,3525804362961725524681010857169,2139353837859400339530373055698,2773090875319447709643302388947,1267801731895307613629821109460,3723878398533602470356085130453,3169277630613869768457377858774,3486193907448908468233561752791,1822441187359044703627729683672,3387150241382492778688722814169,2139411873677871924543833162970,3367459261470054905574266422491,3367452008062711170393726141660,25070326071845360131712430329971933,25070326071842998660240619355129054,10385811996361914633713874610308319,30911660032858976517959488876725472,10385831804612797184986214895863009,22718131052432099414376613625414882,35049271596843900567822913788200163,10385811996363685593209149619586276,10385831800984691560569015720625381,27586226269962689948637972740588774,10385831782852132377862097473783015,27666444769999501867644804946347240,1361277029841945845020242932746555635418347,3050406367162404153155515991276,85080734143412217483360249268320093421,85080734004742378835490790200476583150,252582202618211347725894808745542829295,85080733846253407496521657868344116464,80426488680359608442948388904378352881,81092481971254935984397990439313687794,71984665309959629821613625835721025124265133229300,2047276970872992794462080428949388935316727,696981374021673516094627738274913729299704,8251929142703912956363930699556066895032108281,93910758049052612063143060242438761428911567553786,128617853685743416210352318952012805102528421315835,769333742024239127397485897203254188401755143867221244,265977849036152024794547453,411048357040051771159659777,19797810808788305913408453227070726,862025169782023,870821262804232,60212442717119233344777,4090308651047897095818109207819,114094949644,115170198797,855428100015374,105503966479,106579150096,881816379082002,59178344013533490070804,2178967915721827226400164431125,227299306358159817160934679,372361697308260779380491545,34683302007750887556379,413466946621105970512446748,1267801729386442289227089200414,3367319022680220230683684947232,1198448072523617996411598325026,17850382528234634101379133168567587,33588938105377438162141992201110821,170821051068469969349570015678411064623,80388299724615646050596990552110080650261505393971,2416657238229866743581016606010,290176584447091068563146043,17842458267687227871130036268363132378767115580,1242249362158348048608959474577486062730125435912996175,196733938192682995850503834172878243201,422943688236658344153870995516236985603186076671772715856708781455,196733938192682995850503834172878800272,2069153403848387370242970064074004170425746,2416724951358069471406623311278,422943688236846914768850480140111304937783729883200680533984691690,3464754694036249925786423133356801776132016382729921319144964848502259,6130640704414899490249023323036519203580183230023276840442,156201409621419303623862754978024408575]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 642573821687743527790504602654600534526756481187252935145460974941667519404309662852478580265959963068505817891385540181180214126392167001683119230155141139725267509373158003805361663705683571631918610458100835267257273495821580750017736516424912009764886406172789597155201339834896162544775387297427030455388954122412802366932409389173882288244715667923560357242296458374869537115714468347488499023889121244266375800693630056569740266954244169308874207360144892497141121593580741635296409467347899128428448705077600364717938846737025241778099648719364160057281658955489404952687972377879937796444409623765184141667870085559812350217789769998778582101093050296066590895907007978736399431282649968319986224456212567780725480593923312695918017994720130436302751586295030667032960555616273368979852631890448179630491425165330657170515005264144746111617080263388034531090730197640225238660178008036764048845050634257851060822533028411390541834639940329870560573642835599668371691310130885541415683674632846580431742111682827273333037716182484814052051565615239504998467336627712698363638390911938683095585315574180957074603211738087016712542022746607632628604026138051829296115131084374682577602238802645604459140974477167660182505395863550471191049815601556566356336584151330051807747419386511854764058594269297804750514717249019016520966796237455243655756430624034188695108878167802935575338718935204954180844833302368674726246604229937822041613159963014403510529904291845895570072189620652710427193520583238586949569947498486905057556615834368334043473081234275983830395697646456173644763452707129542857524078315242220739157268483052130981476608978854794781682685803957886821010302463193546162573909917194413882576383649983168749663222492528602165183436463441311317394941694965493806292132821187486580980030449147775229450366657574958667895743249361107811083428377662793730654114905544259832110592909249877385663204574269473684261402496714780436844531454048084319686453455572330228964394340514301607179360314853613213141146222304636129456246884570870151956201687170362738346098731483914433333365949978159394877667842059720590970532546695094438560497771761772789346098147121173228736132100399774375516358011291304401271301685418252946567096719757155528417288618685813886921530211916826504191728216305829323938439142470620462249617304459730136456904558623163073881677665449413054213880534694407580662541347574930778287561127289353869408923345691613567749196313539917777344620059712341176177297501456976080768148656662538237312996669093646589741336426485002896375986966581082299937615541217938093234452868093429181475147543256300305670704911059313041127447824226394828565881843486625378998505211250504941279603419086968817381339865889713464262229040502692226301668781818393345771092939588996977715673671483936441579656990532612074886349576943462338286336326595594975460755341139402689935918055614134567469255181566804871866803701863139311211234035035486645478790860926688532479699484102143738078039164025246042504416588896503264488759395675978228224265885175935117838246835306144408395814206044836314572843296695473020423599336806022492704009340382198027440164255431307743994114642050310521023388277370046238845801675640659158118775844798278063573161109968867470100423656240658405806557810935759398340421076607304749965882122446204364316561520312426775082377220062)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [295005647204031174551422560,295005647204031174551422662,2931564125309631142424319149776,2941496664419026034928624223962,769330087199426843233323743588901024737031055870445384,265994379336573462562359122,252563705030902358955804417944690935644,769330087199426843233323743588902795768592714836658063,2139353837858391500227418539927,3801312996427974627,51628868192974479532009612021247639258900975548191262624073716,51628868192984710043596155577313621086786362275237713390520319]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1730045915183082514839447944532375685647369097698070662590937969801402230085635722868850071632569145285413292144029324658973865453435841379146409298901730528102967472827105787398727711137853244515452002739478612948857184493112792012471061467832014604464458388572360986014103575001008176625727031559589760334499637816041503506135145341697966639643768300217482730278494889824006127711300932722215658109347986823964765696623051387663316605381536658240624229114957823021973290800436084592758945771747213127641606068643774315945546607029268931737084699889721552247019376889237797456243269351135718082347174138686441298777370716520108195421145874507752633002773899227992659821523267174557982094531814440561413401456677798584233559556769031063635869884046966057985361880857066708190440811420490435389541256384802584548498202651922124576985624012251162540264221374417608011634097296966991456663256320503123193462479024079279443376702442809796455573536538004684720953014082069345413962323631426952621335446218670661018365139718014238622653322042284418772018096211922429414814671960711108751043687233008636012135801120287715280816389464454474306892187617409473460730826256617615304564058798816701221178875721094167787694515380410192221178208876227737962702720308094512437267896556055772553898234840474592193576722912723670063646532943223486068820188546445258038644747955008905287236349503918211657042892733633424810579308917515493277864038721837220115794751972847700202283345564824337904013521151094560170780946659661582874560055136877647731899350857508298041670898158341783019865890650738417742767795793128190416875054728952353122687587528780468082471891336022630685994764330509830727186017253549761505112929064785249269934686855648716289283504783867886441039303568582284345536727230674309549934806292169869145781133940747643109427040840770595227850922371666657935854711425201173259432621092239583800800583066493695924919540260471079485758342756399942767900312740424711688982527961095569077342219582203991243260493516043315353059479651470362090082800981761768540237654900919597983155011703573392528504003012187482686791612436613377547238288863167542557825111098520070216091910540229284675655174582691924984077086997527260590082666643033441875510677773184162494657057694592738071184830135993942479927296331643454105070827603541302280323503837824351078468050935690586550922130242275901289966902397970806854438653044055564184346905470562234015273723577426016451481504749333249771577523672136759504991373066064606681734288591651083419282254061104447901265705659356665692694611653800710333070874469709491584272776108531312931375704929004238857884050211186313476452729513606844913607361259340364259475685929722286255629870674232994083218808167401889842018806960412785540356109826626797326388147533625329560372491679344021311516490841522496252483706979437853126148767336102688424379834345651508)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3525804362961725544479736350728,252582202618211347725948871730133092361,15701085895460817213919474221931249890015332505,295010370146974805091043491,85080734083962077393206283680437258529,33946098790743644752169,4522141853204433195,93912364160086284574380339793567019621219611101556,22717170354138705659981423488682357,2179001770810855577367427828088,3070233958939589835101693495674,3367348036162057254217773271419,2179005401720619421703330482556,2281338068571817725767095456774943398316413,1238057318077922088644640557443,2069153403848387370242379714147883511368071,93912364160086284574192155982339019309447145507219,3367348039703832116382893656472,17850382506482529520401278592502169,1238086332297592839738391054747,25962752021863400093065534578936220,15603867948991832085820318898951231973926165952223320261599116885475743505351527287295]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 49858953599751674456919407273240311821913135182883697026257160921765481577193916667946989437302810053235099401321905576917364550831678754781277302801539607613547413986379641377283806774928861901322856284490898901111176687567972743303572654970686709394800534387806498229241796511180342854962233998941794434036817110183629932339111441773125391358069253550077535870607285533283147956100987969755123811168802766573616834936243320626339243920518989118069745740250146166413963028346727147404915744445460024725188425334114087265636966389750873863395275042995659298169471586335347986138242894720033660073490434502030852670443165868339500030309196291400942819540229145759506253073946169146003341312324537733296211482359320599677789055058956853402436973559241458844942348449948862585865596035632150910668192392559736753959654210373773403294619880581936397990447030210498571204191608256259128324770801407513481199604343676016822784539808916812395306849671354480202566656029802848690925696631362453918276737806058480779792220527662387761386617323898656074259231249927230234490681519916063620040564907200109778703031837158378347089588333903608551712035706457964851920107016225315891438343186669061768007297764690478251861611244479733340757522321458512988918873965432018643383645602401472056142819093230724958348032502610702023183550280949122128855319036621008760054642762080429219212254078039974217231722613985424442925119139537921870966539922631435390806853750460826456902759688040873314673383709148589396576583311690403401096001141632879208515882206210967740419225110022619832059621788411779480223264643312990280431509389312680483050641784465829982036552306830128606341076283189954625897244743178072535043594956471185071845444241657142463120068449877718217969822122603285861284798522932348787948775192186986445172813339975250762731072116657205273881507574885692386036912292678944251710325825733932488726596918802341435956779275065879262499117220702873347496353860392883361575666947865881875621428988685090381633047034299181266221306192409951815293761581615206950798454644731772251363058191463917519883583196439399518164127246066999695089018283130276523607722794080602872336140701275403288201835070986316965400848218836449396891023409933188073165740528435365869977486438544235603009966653390623244580651911597193550064195667090353365118157145094555714801280534476601586202797305650349650580988800867877590592502481276063203514025255339331297546790827761623954430671346227697350840036617964466413482776462133203914329095167359729832468970210743223058251344955641473544530784378092880295461516189135012797641381217873186952779258311019753957488006757679857205465113478627200943635126232062488387031008698986798377275505241212301883600839037187215785934906439922586068299737547265841562215865735546757343887755778085413947312937432355982150962623815427375106592)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2069153403848387376286565585942506682894879,5709649635920062250837370382568409782698297903,11463911640635532784935565915596678191868463718,295005647204031174551423591,22717170354137377278219939782118000,143608414684428921541145484081658878374664015596147,16816090467014909798649262894710840132674144896,1128513480540800863946554402797188779479837594201541324,11463911640635532784935567244014470670274972464,3050464403865959064571574143793,284130332990419110048713532,3525793483219698919147957242712,37488306099631012268889,33670067738959441122821997867617149,769330087199426843231782141792812217760117816246061976,631628547621930176396239795183538812898202,92816505682625182106997503616936557487315688901537,51628868192974477034326137157421631560696189456547523213675466,51628868192974476900494443376721958352737974712771663601880032,2476175089826243092169099004898,769330087199426843231782141807321246056879231159159779,3138925056693471332724267606628679492900975954287005453286,1320195919760011075813454639706992785864523342588969739756959623876149613139131975946127909935603771898839932169122683088043533724605163149741055]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 8374154668733518641197930512830282913650614307044570621471679024455399108937391674247060521875379983287221041245681942133777701123453433345192205574767529359495411976874527985054964038200137133575628538070381729119574051863363740084053435292490794012494957793816653713621936945671089110333400713997023023700745975893191659826674835847071058662937229518235728035241915626731017703770432529679378356317536782366522275622643781854582764048886057666082007482895570943534913313678565437346830103671691038128642112578354786637890694863050590750383461801176239439408641092798777682129705297802298581170286814035886065317786589627948354314776207715697085701318711149245115110221179044981996672004182613416490336609064830144020746307754313566207404946507545427840365589020082482666983063124004747777752529422943987285208359611689588799438642801251710315682846969486404318346731421661379456849103161653834921530473271820098912857196430002740988969029913633651761574324679629093087586834034366470236183663570618042565287427376902732814007396038048749863412848608332595760747492811721209967798484816897528964858721534150803032594637484094708505720435427835108808138155506004354078377986186407285458765174942133687227383161860153006909063415708801235122975924012035873668158798582119335038519313757453080798679736353701552550030984512821221314013748526395524612258382572693907443562769060565793013740332261911067058235499695954353140079491292243697167915488887879792903574242494452088527819167498977112469757234779715633218533157518531258753934752524201829662066122701836709119078624952486826428345158823899290138731159562913598036945081670571923143879312597021244059445611013605807410049953375483222298601816007686365962309691421837375644805549273276346064517208204524727468936689108295139899954760684063901779870972889203622395814794348804502362893501733782773034394157929532015444041279299756591558285375005322056821261026907979583155118799800054996327473988294049464288264634735200101337746625291193597873235757890616974219732381040303504270220304870153705438641867103343830358401206860702592102753393115762559180556599264981728232598016074155128323792828645390262599886239041266915513640826966391006477475882635975160080059084609000480008145139881235451427914319359142572641737290676888142824419332848368500255880348432804315460260882432011560591125944552105375197753889712416141061946322742554995234791583621265889922646216755515369367723000121543587998079129027990592423858741173391617890050278982383221168717715412711562479423037849335203539139028891848826858372808834283562038709517218972587321690235319364053289330524200582338796480240784075617729966960619886454816399320311049484388269148134169332203466667353251452821235423823111213260560886218715452109365505298443781940406055686344515072097676450930879135633193044386129789152053039547228650399340107256096638018435990788196553532229942029662571114166151232033407504)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [680645826161658229671144861691999457561751,17850382421848276531576226125335705,83084944790788612906394100706583563448,658562875429810504528454228028676507912712211330288988,1399403276444767185661079823681233251388766,163514516902550386756742648168316194149,29221804551707462159734,422943688236930754179086165216840035860782935799139366707240815995,1197937503439442540802005903025369930026437,93912364160086284574380339794009741463593866939895,696981374102832865069586703042375589481978,253245518541884337432752741856877792767]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1266838380149358049326286749393793117729607757325469371639199391953604288662244489778543879296244097303269307006104579167494047155890462284937598129845995143042188208119307347468012168719861422649661987453481293236300930027506883796270608739668702731441287614086790768234923861907318497219522194474684261519809535876846973559251437350203544472397627749537131117548905303263572305170367904778669332306138002652015565044941647781206943206452563704662846472395816386478687150382737577137745283539185770836493030290924876878381140358406256762818513234544115067146735938127455784540774020709530723915138064482436803523360912270318552051771313627394846127587579865976098745296799839463567224549250564177419870494784398361117343963338450146905475848814128483351028869031266748445326513990495610081363963987935092150051942788274347441396971189100494480348419443701730786326866276044571446191640130233306073428511596297682781579431287927618791983325147035672055814410268027762094593019978835513014975654116451111164322637762863008949068405371854159399487823765979670145456594250727916406400757580755430191597112805208563253035246854987592314897632429220789616220323320836895588080476942819472426865080440020708702825248938680262303062517089621387422259548563725943462584211700055283603772497973169434397121288420402377078945676215613074403952149289937345641543695682730485220473975653399157296187560790886753523711484061724379984905829169799565990855706824983808351985666644611060451329331050476626890207049555873646363728677938933512249946244717388942329775183020984833952481862549960553714044063251118584437890056961060657291540394561067217628278384209192340209157368652901093228190844362091080930939384659424954796396305221776381195764948927255686367838315377005504548863370175610765057534419924914395451405876106862876630041929356695880111568245409882036962536438004012572309070119755758422621835318326014063104385549647800669417819747531318045418140620196656094766313778953464573821846074357281508955190125643936730775916251531735211793842381676069647312408014464912363361860583938926902132376588877677169174383456563318169464851818261655285800121049615281017188014126796408240971087467321744957049947222301612187320803320987943358031915111070326591475818967327571340131660647693505652767288178219268688966968851619814403123732583814351023648484065807180123011194757072483499061262660774845261483771359106138196821748310492760483032388851395193722098059220776702532055915250019867788005939966708113420126715761068687222851212736609083422352326745204159616787013641424725298444711119813688184121043643817873775845083646411210626475996575724522578598143627587148620090288184358684327661306178646397054277594029716019386511907141324085907200809469681983140083653397974547247800899206466842689418362681917316222327363109003519095797972995987062012903677)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [30911660032862518527024222683057665,10142403249899687445942892705533451,21252198551937204506174,152338674418424285179170469,153098006029362289773001891876872226947936019304109,11463911640635532784935566358318520566124302048,2179001769039031366777660395358,6302352074337704830439141697841527030797463687709038923628,3763648431812139080830341238640,422943688236846914768895081633832653197341935687636492685734760330,11463911640635532784935567243762236104182779828,769330087199426843233323743571974882544691544427778036,5709671416650001142848737898120657590289059829,6302352074337704716104264789654978689203563236719346733052,6302352074337704830441135864353758063033546181455479984127]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1200293798481197430026262836032817677820029228618198554038128982074480214629903568913637844554279079423620153339842594323187050287680201855335306278375754952098740257239934394582467859959480249463938214344709584691349024799954817613637289931716377607815163127875528747540564435813983570304034295280642416851534869273635065696160982272664080263839324987448575689575751925628095003661308532615905733265302970225795461825342274101637323019412906575777036668016866501365659659788734657750827271856719024977759958202286020244187893619977336016386525492940379681736478366702944461462200272596726430148233204727503338681707826437601143937881660631592075405752678486191584812063677152261495853914430790426897504127177012470982525221387885944958024322941834205189980370096261814363154891541082186879196032528804765575157395283570362485367911332247542892689351705873569574753386666984084137153300848369933594239470830392106720986851564282434832490807842710855063042003841735985786580296507742027505289238086434679866849140958865099521711198315492025048693176783792677029937362560317140500117050299704688120451608758812438550543592522064855061149596041972960131386952242761083896477763388367995556563974757230238848565250811933955492418898453849272094934362984856651747227116992412975574995118973656489257592836765958980415156121939474162336870743483034664023029392056955200480188273003751298221591590045596371608796316817605997284052354805075243248018186541586385962653766487010196110109764927280663012523125148716116066953901108559642588092747583599190609825341890767150646528825554814140170502715201512611345773670623682681820728895400086322970740859078547764617557201895441128345511862358504420106199639580676778920260661705431143364492416692481040450941142862073958170582469702898788596779311786972913498641799037162751495434444691972098138087542935510881849766420795202085309907528057181266066336277421333341662469619176406636190394584072955455312914894500047316411207811124632006103241856980675849145829335140815976334125884933061356934349138064056018087830916272564208831812177471994262434599680976215424742454711666547188866714223755126570946752051666589486290401987317035609385577837818583258558573012045805650574432474187493153938622458182571712656527269288968993732946615721587612795649972322727579746187311505876872384672900483128628103834925386549384477170942376403315042900734906221481585155498457638431343029587300864990057074795773249081062551483896737159596430887890569535360220015696547999924318244500952109638828541683945769002112145237306866092459093826414687707195654367998635683402686230506327870157853551109791598062966417801627868405782271873313168258894834162695081036464104694888575164852053166863692267654988280959897773632376641099181561901604030539945334214504374201005517993299656)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1399403276444767185661079571446667159195856,297427630301329053899772114,1399403268736778063039937203152481812238608,769330087199426859184465529383775465843601315493499225,2179001770810855577362595991898,1399387324735341351995268383305192583909811,769330087199426858519851531491317381691631211970974147,3138928050944772397557009119148202581972401026570450915785,51628868192974477926355957727042782970640500680870230829617637,696981372398872762995414191945704996131321,5983521154415324586762388806631630409835707925709485560319]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 3943668190705516779430771236786255035977673523204740119636926729956814773359376608118901438648881378315497442064041424139650975724729515154189559713759729186918943733510244386209649807187313382226743597033892201269740268527218278261252453851566972842490381243343527339972744227985736118525151996227033134333039338501835958917511212565353206236568268216221206588815892747418123416164480346909444949885736103612401398742761841611609043857100356176158639388898968788231172398219442297253609985766288556601982943243273799364781613305379103861204667974281666422789586520692708052143146507467456460745401121671767444020991709677104739144870711791005578061189249458486485565603476613093564920272039481207184481797764858184921699906141043470933021289749700659121044408022306430283069554733824256820637155231250788005098171466838907518212684384953967195466077885089339446898343960079702976086755588656763422557427602662703031427758107183264894254603330090888314159173609868088978786359188819819455289413938546843816434579565663460860333295746281603817071014600791212701028732637508418458122681207501382536862051452474049419788965758956982722807863444084097840559811124102397137752482713294618452697570503286718415534565885588152834987688529328332973945389342853915531817003905406738631062245406630792164858411388099358004567187633504133055396875219669401025323104684410121852361390990476354425722339300564884391440271677044122300761086401184144180698062664849705018340177440948123895681401886753037414409117920782420224210763849438276542029135172549754281527206333694049057038940123120104082911130025096984706386637384975830137065731324750095188016983755405234273434558765644050139533124987137372559789851731100482615609227696515509346380524339391682164861212379594540903226551814451699799483186126323198368282647455468269235743564524424733878483668393158839676907037285489998703089980662399536371200762206412670239051270974123929237183608678142734257356253546122370292804105581895736165061751052019563466789121632583535717118402458010364335936434803779258575577165675719400438744888672019839352235971833199664869102159987674741172850039056750281727298878072182538376258621758428717762352227842073552446262240001811662986586846180942854580243275725492948759949040455970737317573043153350248914577893375172127922271204343117144849449424774649125931525699105228864402610706453320662690000914650088597233238103172423482971717479961118738812334339724335228659752934326427481008038471033329812592825599343797303327375257663709176119085510745973982478479253362005010678432081304081851598795717392669739337108614129670375638377779210475721583093940909437807900912320728110755645712452311464441833151785119121011925703916188952820855577496279420388132916162663659640466555624904167550370049587657168947991377578669195145092637131996428525398790907545443566223980)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [229713616150447337394426372,696981372398823212748270296130104618668553,374776154674522877107851793,2486078603940798724182912029222,93912364160086286440411563902748703819779200701018,85080733846266708632088552369308717666,4248750463800835442899757453962,253227345304784873649711354735586595471,89157175716893989038606061847684820823159014576791,30830500659705648410520292261548744,204716121522546434678390567763966710474,2436527156283789456055804383964,2139382852079341337393727558396,1137492945529799490874283781161071165668051020977951526,76335859382539184564500591753446015936212952455880838382244652,16949764269774275349027720341551859644342129454,625343360061760999952388847648219069169204508450941852994381960021,13783058451582926862929649675271581595222856537,9318303298763022939974968085786083032958836471031892202372,93912364160086286440411563902748703835173974102967,93912364160086286440411563902748703826377881080760,93912364160086286440411563902748938037747760157679,3464754693231236139172269788943227463219764196760746581450551752840190,2416604040476289342637878825983]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 2098704330453404095562972582406855311637359393673082754060387212070672216674276241142580529161789969701169449038821128644489407818645346197165088872791960524880952582332751778691468245765730923934561095207382910504100757343662809611614558649944318197271268121335511373988589116613173912715896425403337237107418395775285252199482872100818040344153839958104665329717872771138977853009256188242874999670244457368001978748014565348309068197635982972802926869319737342285535578562616194403337918006858786285404583974317354172710838724449263703039424422816436486708753389546137588257147360623665166724913551638271580659181004076596121367954776544914560469327049192980987773846367119960716307393912642064812785216315931884278136906750732965900982796344217375316347951794353757943662864968549622220772804329159609943496303296737764709704063991063335782356472492886173187515872041068130446898704333001357633190702421288554089538334427906538485068168849469726084984404294250991264460675623107245939844816338750795977703361039737888184453568461329317666178879575759327780722485559896558471335718003114671570201373589917901471403638385239626972779818678934542845990799514316515790607372692401281528030743515530696365168191960576566775782349499152500470499029624680155227819503248910513323630897032472922397088799967205866357699352993401486854265126546110607391521471490291834468139200848800795285136898908183925424335354887039335811882256677346801324568752148621639540802209654761130587601715252345675045393294273914519720259507510011918477532137581786524479940667785736729193564409600392262719100039289348355164465095323052816959638824121353153718390654136271674842910785892289508045667783527370809770912783463638255589627557077992801791671700012140383636903781229605014688966478404661103414121546064968433288383940158124466409850841869805751249374332548633284000433976444385652100433026344681669970584387798439780331448821778728435984491294468434172639436076573744056739737101794019238268258148204920271095073598147846553680143509953505095656451792135698705851704400679681678784338421284658370054865226860519895914055334560973753816494581138856643739516822055158986300211682269454167494522810387481746452912605839727737958125426115423832987393641308702135090841410628988109538088083301923980639655022000701828346918680777922245040791793380652050880116116114671755609167387405492445481091748846159326965386918508748874739885117690544029359613879948892539670681835035153627274231488585295289935213942754440276809196236889788134384535329507733021944562082394031266164087004136522184513196737780245603426280205246090185241799323766085875978850479832153378084086146822734613190663112307895812660180184474892546739996625319838567200747203789778080733526205187852509309972054228677793338606903561923368350617081691606976065280040342670171541806322362482935558593746265833303766765486652627034435257616956392190602524706573)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [11463911640635533012745552234222253884250182737,20852733814431123336610202263770261,1862012952965412979687772017884,769330087199426843233323743600992053946709211421136249,116066324010511269089301882,6302352074337704699767388107460468944058300983941989717477,696981372398823240557253964488665215948266,8578325284180488250273877256258982185019139192008435497654607318106112206499249109110429101905407]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 834025488914464797574378040915411495037150214097907315868788155369805831143041366703207641934728949616117605228058576814457720418589815617058669821580343298826992886704045207044438962425751803813760809363182792139818659505011316447518956108375245799454175209577283845070691497835746280356808481309066997113795283049173254845066686705628055060001087961818741559213094635597547737752551304663673389865014157854028699077171643982979467782582532866843987212883762084526205361322873384258991711163812427590310463163020305027980490548184476074974601600096037722529328020431467589275665443519027483467736004243439567807984374602848991385103130105477404521854385041685678151460011714314003988744415088606043768507212645438142791692557367543199598943628249237440397245418298871431593636366095494359876092575230599194214860323151848873583886699342357740547811685264272874515148371548330046892937163230465739106923694043014453027275997539775982377410238188549124750022309875341865703403451176702720632205236849444226092770504347913732010897639635479910852434400560728128565471709105510185977206529913251735199605140629980513941922801656576139485508391457622699432225749812841483896262072567130222153653774625498403309015220719507155301063019150079440300015487382544450931924061123880866534076882765921177849822949864032251102162362847839478006096227040906484006237813666838110010924710271723793593461571878339141930104238836575978869841369627757400399314323854878036111817100188886523573408963484320434179896223889002022909110712727149846563760338033128805107518775756506853628350010041863147686981625631813315143172265405674230106069254792702005767255630305844226372823058749192286501414245651583131255366610891284296453426655638072996394518165685492898354941047775442146356785087351109433411533686172333400896007505996767182776784284667320606338187204895222266529546438788623213062193859497670913748199395559717183357667918134994419040505994962410973746051051031433813757761823698655533240632788564141419492109100220193448101074896674330957887207387998810703480429124304076733613357701659384331720954769686827808873135799910714670939228830438557496663129801796938552578828635674348637909047356363374481420889505106041454397012724599294488201700426585704831864488635754619107241017906632486649831238642147533444502694426854917596484735330016004662352082836928995472097148311688368795433957378761033249206366039710270489355496278432347912993273415429112019535242721743629160789106877594080381860746511874913836507463313760393557683231736776136151966110972319990369411937057582739118706182859993185397101734679607745578954424970732444018071895403053109965705850464700799174307493740333106409797233968895654926465234763197842171990350837561343107666161886747747389203858343238389642982902561560990000)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1399324177723640201336675485869274207114805,83085188219310683691090161910275528269,93912364160086284574380339793271853686245095691889,27666474501111740766217352133105278,93912364160086284574380339793271853686245095790334,10142165548485412056689445037561617,93912364160086284574380339793271853686247780702174,769330087199426843233323743586483025505834809335142373,769330087199426843233323743600992053946709213300840435,27168509117372697591030699697453663063459750186902469219564625220118271999]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 839275476531954101609682589343781072594413549403695814444158326292274863490516175235352415267925273613271774518007770896744056587476229307470999374701580806588927764468401451041652729525540883879666929207923161256575336449457786291032091328991452764238873859722441511775764076039279486269144063077410530818129750490775457707990551998173511738306237400288500325234732365971779724320244608759572654763381317874567408963487499711183398457651413360603225608549813772606860635550867838427103208638707008004232683948912873014944564832040531927205209800984949371100951788498563034079798863577724438485892702442377754833650009472989845857737485834107585732660896198157397960004399311939978688024540200320834994912748481466191430763739771799018660846467340636112810801885031987282354937495409431020773278808003389152796092194304808534098643967524155514586969154840921543132502195614292533755971631990451485125990163753931870779953204007139188127005410586257925665498053876883957472977419888161640386397513437078381699238023147953163078776800387803347278068463093560282217823389397279244289771046461876378016531417133573836192290316831729968519561907816773253484374631088045781695156106978292283866878576378876352303767847299701879434029446537990189953433431668885483503957326758816194347459669018684811720261073164402831708755087179094271527619129370166998106934844060645047594591816963611964168650163867338886391133982739737637477205026631663407000961121186200615292513656820060233770761170585989537952980301600948938644522478928430445340790638248238614189064923176319280697600147436108576217165089189215898710498844029699763337244793801069486925139129517540526304861004457076823301814771388760537114454491584753024726632610401092625592368860967616246523355439220511974386285095517361319908783150950534089427507825922890344233084352646807732531648173036567394370002128205364890574208706408925038550960585117192060265347888477592142014157517763416912903043339082381233637563255419986846575558488790262830047151927545655755942098882999264519691721834752197491990237953171896855638602857391712622322037526408398061668541730127075074542336568741114419747607358631721759924842623762660857347603472560715763242901119196020655814972024883357230813083354060445322553197708077601159342916887729467055887132309824865067559801699223268375765595989855156584320912300825438819393164597907857455120292305116552623459997898297890701028714132572558634124303216891900185311316512235315985121863599702734718813506621379290958807364334578583263217787870962439745168053234277242083293306244627239005138985315719572601035657153565228963524727030584183079968447887125639553714804189816937338195585581356184488083187339482155770203197109085832033446102183747106862073094918558259849205704822482409236682090520294003417)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2337496778513196106977946917243,1399403276444767185663883980979817212729783,2179001769038923280388214118870,28383270453544959956024691359164908209320035248884177622128935932551158245,6302352074337704699754760117031491904512201686128814119410,6302352074337704716104264789773842697329313835949989976565,28383270453544959956024691359164935433903230868111355080759255266036734463]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 8435316382482230437861336407988136665746558544570988570016052327043673497382595620228184489858734687719636554435187684583395550902820680063381029629124811233338162074995022762679590487042954725853542168730010936233502617615833192423295162162242305649339211139606302284711228336539597484106374535357377189671148357360043128613037809541438515368166029335977798358550204362890404395590373945643524218975038267221130581852257366605837508866188561191355974284010593332037470661411308135972963929966232907155374586583353633992072840324768942431520078720297681665748873667128856884094630735419081078027093021907615101093520434644641276332510061499933893944707780748920431696699776952456673192784726919566594009567611394084102055277455162159808297659021197933411998050251516719511810544013346776036416758020320484062596859312981250988934434895615581714933214507470440025604730004035496741048442539493442688474314752124844790931718970672553518567702272797058573769214936640923623284811696800095305060715550415117666548927141345693161154028214652148357364861917032719382181847135202324080365721085193604586363536747177242047162303740685339082383854661717761060063917498275972015219784498367820458227900747135511649820910142435194395573407765159045844759167377055518839226941278078775821487682581792258873725828917120400717989711057094532582748192446013102419581918865392254164121036638411417102968886696014151183104389605923589023815234199477321750544433241478030905865556430649810375802828840827416480164291954666382399540323619262790782776880121858831782387353753375915923475764761352514769735305339898678411879476387015093317175836500489787686219598266336403676102677385680412782066247012095567863885155270895326889172537638105616904438744796443607832304616559908002846229382776999136157236114736589038366259326301944341338301659848591698478803776913429935771438821710096286224467912795063825872614500374444900363608161012656764904710357354775152195972164259948046375866116268587523002001047265128995734732056676830948605302601326380246239027277897808667820661205018497024580888183234053569289580550969458029598902967469468001770664118769779633757654278460122116659034449415394403131977021447421282117341767461073901495362601357809330769671165909737744106986942206333703253548082682774059475414707060718010163382694860671107022146329887502822986110196133323566397984145419492111895688891130001282667699330069752671456468786424086197404177265543227210312382977434631136168431922639692471108431978215609317524210359791620828477448279857418416120394036232191676070781032752207756552005731603223009840055256355042781614013184206457837773860693449544382853072775761456419777581340577948289787450897319685094436823084763569522601565865721475864791633371415601148913632364919430280983632051657872726681405979810356010244404)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [9220262503936386798729043286721719605295955312307543530193,11463911640635532784935567391318174295349713761,2179025949326311121231114689382,422943688236846922076581674246612175812616121977623558838507461489,769330087199426843231782171517882041386107431586028438,37548964881234703253675620578161301051240102129533726016807194145227168694,6302352074337704699754759549074489683477713937321583074235,422943688236846927557212814243480050874043673976399611298195594185,6302352074337704699754759549074489682592216178587996150773,422943688236846915865199715593598086954088552223163753112391015416,20852496040465359324375874851789817,28383270453544960250263835206173843354192241723407731513961592777186630652,14929051910313162858783398173760511]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 5659208675601810391750660040194230003295234464795177283553841756219538500938034104236845870554824330704668813675145639796877610460224392729835134958266309901930865246784467854192512365296114835116318721235956620205724446218477791201299824215489202490308233404836415243768730785586093743741797984622708662368210729512358398705299022045389941932775798314566334510346610885952198936782703202744691117848005384350546005446906315522910364356589837246387878433538017300280543170064499643137712456514146820210426573251050286139435037953014813314926230229554172102175913908651897862679917519636778706060792464886182253851458655282176085276846701438424316900402128135841957884982068415152225622034484375635852554351276979810382166826812659161358860637627094092869279076203333824130854603028953637694807872643648162017175852730370755511525361300132524788559662041257591975795927601969803313772313498088049150821085835648850349883416780169433795424504131948231525622138460469591851708385903692358799938465642425624984195998155929572691033927700753408774417868879156988903385685131352719553281202715270655059776412251635096102505322700355999314177596693052218612430444092922135962172118636480616476695690430147850584392176885335918159027403153764048220309666294220885111948901869066837713125735725413015539793369943774148441327149831728003971158952852382804825251422900075015056423747621465650716811338237207858615160256241623245425088043512149677333709297342579809128927929266229757220326541839143068652017877485960587398632882554499384470467593543979863830122976755888868972540793871230871051139124658880598234739523005974752458133645947662997371217023719348620119167197884079890046691708917802960916435950372913137478755489981169627905241638738857602219045733526222677709868989971001992833873620760869789828506150234120509012705541727571209102375687127726263915445925913142911231735974618688260319084904902571080990593304980707724823869251704569462723047086988757683506908720747271371898039146639123057251229980323446408503745821108194346708470313763048536280909464573082309007982027479068402753972579748092722061815310559870905242723101308885552436968094258987109812435441962178740369578218917107076659217231502450260668997449666628147726310534523845962961603839384325076720864222025562792828345469158201759432772310960201777294821756055203526846472086323363664864608082349445141416722698144041954588166140661382122529814170276024711830706651108780698511158591893568696659102811765702238727098023916476317929359520566792313785621316727873311987503840243437547914412716616196477552733269969965715689768527156779764288645695580039261459790989833548392072812331082907729776822929864412944477802091953046016639965551718761079385005633834782534638658220463606233398848132707831138359817667511798908693621599042119511454314440318267766055047991557934046477645528042016)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2139353837858517594419646717103,11463911640635532784935565620430743219232759170,93912364160086284574192137845499975793647561891222,295010370147080358207315393,93912364160086284574192157189346233409827677593071,232515751555486394122539894239724092431406972697743229060442016035814499081727]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 32072486439439743529237989179314071671004039323332905447544159321855102754497990261170399105199275274169576416235802576007920105876496536564720979257326870167201684702481723575257921668136222705418541089729328104098598949319039639082929334392179357806940868673258175800575795283362056013592314083015378908765812738711649912755849899867119118887957335353876936141130532814647268466004272414559922732619419289924305189275602412245238577733881182570080878770760959557999317243293622417396427051532453499512333698215520906366581936119448055365779734411733334790950336059321575237879631247210092259664183893215432601410217721557364655068720385106085601063877264212430738140308839906449639017308775532607704698386048648679215688049935023800295448105597112735585418094737148954389886484257422070792721648601224625101673122359113884784336539218361459926738373471968892386835135461262601290133247695313196475596948693086891481370925738426790746627760154776893461094523036582345599679581035632464898021490629361086049361639009632516560345103450701149645879953531879702746947427760069364469536034088953264741266080481536511054574968493609160577523169055624846003648595575103276393982816018307214838784008217648834572398540403627523880219626175982959585167633545114962139478704636208674629471136416444362929682466931337874033626094614983337650452222394215646420214534682304565302496651844245897333839422776020819233326398632751650890813447562999152483449780998682309608230695013236081460243187339469853888345869483210583784436922310783791265479812322426357414158529268572845442369496719177384104538850236799504364427716406492902704140135997565989937893517100339921538860158708309347927053777932400164001162864230944006380244143471471189631376984459477410952267586336887828422267260356257195075033602781746721302944451150366828685889726346274945994647145042162399222045074696047301218811879513711410303317599786859297317556626375856171226680171973924865328968068490703218120611610303377880772535125787663844791774454367314904234998576540502658528389174185143315515706523970666005623664576379678157100161483115931427302210658732892319057780127447753153813973422530642108812192595048832617696804329904015488875609816768526034095799398151716246865167912271085621604211935100174969171862411842263889656823344107502590555087568449716771370440523749958016805573760554081090821915983909888823736777528077498432909597331427565719818505916048982456582249243844959438557893522007659234153189970500734335213621456562750501736146922640217060269395606722030246400279920029970961658184564448239240652243238951413327290513290994628668943053676959593212897730334208012711711572027420783844272904841020252878986853155052186201271366896264015784780791184312440296600382200782347988827155328259332028408496344169277650765352)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1399403276444767185661079553432268649717555,16994507336250197357421218864364076803461635894,30587141484038614541141845975654202,15879807573285695914267187911743809133405691728,76337110009657512387964034547926405789719976992126498887884661,11463911640635532784935567243744221703793598429,11463911640635532784935565620430743217353056230,2416724952244017590109391314925,93912364160086284574192142682236307962283154006014,2416724942207943983298039275519]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 29435975827195278364485783512803520303196819347385069093689175571048476875668495008584452583649892911038755536746123743518373901455997422025375134112113403687485249397056822243565447197815467703855381842751993890610686100619404594219525669978624106243490483284531419434810861225950714840768841186387590417352605149984755596245469701681269380866089178960595730654185246779468644116544726059152894371642872050966726762328421865184951030825301757667585249529895198533863549286159709136060292376782969623645576448866101105137917714617407030552193476201832821996948967081566311621015993313635610326217800612949621514563674160053984830704596036719941508162252794149903795641269512723738824269302527658567504727623113029341483897960527226184370470605033786155947458689847669427433286223801902930545541111323845785503675138178221610339473762758253455655581849733699969697008543938546917574539019732431546720586948725399489764064758858793035579011322441142362631158387320037829340306363604721238441805996747619621878019212428873307909546658448397671526985345890159185273140390718573761381485331872491347169105983754750587972492110772695129960828703981961700435456243174671587423726160187683783979320223038145962330940896835709660758749929323429394762633339874440761590507755492810632644356370470582577834327290353954968674982818495420831285411017513416542839469237108357409165445543300421963180469454477012931627036683137676832285388694202443571212318690533398130469886027163360410197475660409324099155355892658827307849947556361797340446220916737888528352363248847790688355768585495169628468900418581005284327337027573734632117182360142524257430148474343021094793188169322485019238336646392182801061079907700929154867221355939520025430006186606333769936231484305223218056419629983009978737138332045180705698301527257195708200958799283204075104811445061473346158255737961308874389895020265655943668758523433586865664530323983198689762764763040925872080964497940743734095979305850228488213795203382184589992343476347592148619272834692920839186559982674147090389061868992836508309386855825803346488505478090751870574246388940018752386820380355253409055619587179651682898834102602376560551046186425424832863318350316260416371295498155290682311442234656885904845666800831328889856058397318197242654257765315636518305567384491042621343114260456869567940460515090030800715423564893164708861131031837664735176662090751538151353161027383814166641081825851462910030254940766506815846879963723183855380943813999532330567858630599901757818980669920905771917655438409243178420975924924989670785989252853487181138408017443500046501328302036091880834447442474121543029503227673187081772523743102887957674518382542801224319704338455487919943912504848380364332057643393876096934581599054215654278110808011065989031620408600285)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1399403276444767185661079553432266770014235,769330087199426866495219496297295847182798262952714270,1399403276444767185661079553432266770113005,11463911640635533012745549430028924304246628862,1137488195649783073727656574474495090166729922390712831]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 28204201538400718036531990262264412464877906759026884435917073015644693004272460957934748275945565536320480956894051207691403570118154056812172207873475195305270975515804882279804928632852439298392619215908785363394251983391654353263149579285604973466374432330082286400244731714007920592293379264583776289825366568760409994523800517013922395831728459049552194263733396116178029663873971695590648986321472542513124463753977821887255574630455284295748950015968644496904690561411585048557641629051869448677324693671290051788832567277490063354712768321195902539208568469810896038090091968214813492288726626706596637146763982454130574787468654229863220548492912251732023717896723543279228697565457786100605927761181996167761507911990139030903554857105919286227342799796682058086958407251252497599681184690470020804592563319765287101326672343390310030408830098384653043919338480010119897312364234720986392500298617747770171236078363355887752285260288417434634589428931899485932139306705673884517819038662117648547998470948338856354916249495560343460197542224464032253757916061754712747506570992960148873659118771605094365265286778415430924805686419938998471552526469739647268273691439688035268555928975898190512999606695226407759495246248138674244408571109680228675866017978761898935084104149722586159077428348480141378917080530522831783811992764635106864745220765110828758761983415903576549081991390623714569178693182548486382758445708853872847013761748674290786222464131237043167313438061446040056078592521382811198325623470358980368585732527219400988406994297325581300835984824472150943375397266981402454163561523896614994443061666074414697811286475784540195467561074940144045239532039615068599998220000460680649363139186410166237682785471634854356639374796151547507546633569984256372699801110883463072655701856861178333221714912361259140524434109432820701374255052923665062122635133845152496494187885895677344441000428748642532903465203086034256027591927837308835701619795980307699121343425169835712781373230554436516981236393724015070274957829512428260016999614510031349324980049690868732703530998425866522844973448767521083916760662502034374006519115830636465173149030665727596740827498820179332096358359487725910865406889677318103065202395735706346700019352261937619106776727882039548271913072721683733417518310732953403399995050861792581063245442787298376276798714220595589300447860211941506393264486806504688343907068943179973468435949839841676519498142548574065908742415904273366524855257047562455941194211720535691083123858528322709175802350766382969852701382287515422732384766865754185112461228418209790058019611733054176051353712008172773324870853614293559859473096488303139248318641507786646334283174243836140764550878895000432284541533883432617060489896214370471605966094407423824548)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [170825595269136619343393500174837277555,422943688236846915865199824489937757554569779982303958817452123022,269610677027052084219634575,193449974245240887938147217,297427630193229467627578258,6302352074337704716104264789773835440084795127455852454804,1399403276444767185661079427338077763724184,145083791226975656379966406,11463911640635532814675143143881656372768433097,93912364160086284817818772635711582726837368579038,24989077512599129068293972283941855,769330087199426845227571583545677196049180528336495592,170825595269136619343393469386901087219,769330087199426845227571385469229970765183331079742458,712574186440789947331667257507557127831457093041133101690678338559]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 34020524911304449319491386886175537788952938414643031961745622867298372861082898721810057642481425482162234540274442580161462562270206257031480297919896525253784710828912020768138899886507320392648938117650098658843708395402053825069562827496690602646493620510459298960869810481388172332828388450791842197925672744935594875749394169563809827885873263377294582925206926209895343551828460326477336887143344647720319761696305171287644635205695602645471885829987439194248648276605941509099456820899735738411927853390123564223960705763099917112557123027213265629276213684260130958941289799120579938971812075515794033300120943001129773156653650528589031222242404357109017877620350367954435760897493641805608191417822552574155765727369693124178835510257442209083371876400607100305245847333063066511371196139495792203018743508594054685568768017242091570605026109659265445498008464926204773547847048277225707271018433962354924155618599664678417051849244018145274496308298188756908937238333738123575459635584203648532209386887864475683606824981142990263774384296972843705551889189663461515644947999077985479196820545911786172848191968492308508824282248157375572851824219991597072307978916643752186282768205491133323854615637743108807354359032748856234418153810152335994867149145613743412487032396111743149594599515658270334812950286998780202795561173255506980728315498360904380861816100533479808818750638189301907258695628780530373762811057052941406570992006818035495232145946859871051449457363290234721266476910716665324974368684545701433467527472171091395099952511581220280832416533279337740998413617105735012941253899469976798262427603025757939521471461503678770462738892497410531510035197434708585952072752876126930238518556549336082042525866542048771886725107551821898797361372548383926482214242871737147997977252182151532992138486683262269805319375778104432758375110987400478789988415863409072379350017154996809668139349206793976241088451378088535363467847628695214467142483581799568509226288138842147659923387115792123377340935237749923929934855781856010659452531508527861846028659071232291180245934646512647882283778303943241076811985417344050129865319943734876564181106506073059211695432809252591219138720418795950260408810912905392180805797332848658584291703753194671826843398543776000488867964806326190422016452508038281969358504408748863012707165605391176714884126315079942915117953891755082354791248064301570000185055532783843199308832740200366987936865367431314132604160255896651847878020117516803066619336584177702826462839639362679772641747343866224618012431691819340872819331001659801075777707299048344815520714813204594459540675005695527647302649607992158558840848801486522219614536644742471688575599532755661960336520777235533864331794541537025068918564756744790022138118144710151359795599757223100397695868227400)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [20852733797502028728441585618314742]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 503 s42 25600 (Replay.Compact.unpack 503 25600 7499956799672806096999474042020853209557657882438686597426470572887434952464093283340017334074563469934223151569870047959778675471201452162271890037070859909074698942308216590492350824058603904158506156851331199997868993484895749923206685150139025298105724315347287458163641472652646628267939420651116324966253545725286189497269241218858646615501598027072696981443296729702236196851613377160105326895139810837195147739020588015982284547945254521991424898964999477663565909085504657376214929733913951763671351094838413264483153017002037551528642400142194035976419905060871071373061686210608386187309594864923029319389544991063290750463669262280878649235688664548264436280499338434974204005649312139903858569474533428138682349554814339862194234847262552273951259895862359284980839276210136889106771597214415789724762049894111652967136158339804600621846671168430044507157242954046886136597530269476401580204968912718219481261698571685537512490803739177423146068260192202521492982292112254858251563712516808166875834252085494526306590370536751322456425345025285107708519548795256506240351429483188306055253286009817290427233193374656502888471141819655679684162452302587155299449159919292334419986055953251323014731264966018231293262978458191465303304238151230453939411479767783299640241657419738791110481295760675328886295459890338148243681619721616577600326345507420995948221566311755448397952710235057685288194252788024790873272302293158872559425544470657207946470781037019696964373255394256937897015923250244012829349322478282160724296785607240497386187770831746009182175142849749827197126747433406396235485108577286148944778586827954155567593130353928705124392303558413702425235686391549391379886695414525064288440614373564168352407596299362068374042057850790295521772675369063715021943703579350960879629979865988417280870204827172674669256140024786970605783661339535276394486291163878034867715555971399320680748241792648281071585485937935571979105016354142287673134461968599026315412703013075928271381840917624225119251395953266705463694820626113520533040500334975003891173233908556349248537320075329075876231772991324787470303689791971921332035700335916273335205589339337837250024850542586935677165565432458554312870403978041543706309596145633582283866078553528302731072057538033974582132980250499857406192632839859545142390130885842356136940750804619074613550083249761592584683139621605648716776935340488270219241842697340157320772484621728907070331717081395340660687377890679776971917820379884818723463942212878518251329398415297404882032140332194552926257848869053121705483098117829425794394273777820177753322849877137859883651194117342528167569171424294285448273257943316098499256596649714220861927189020097050399357068824218773650066602859153)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert033455.Roots f) : Sat f 231612448029353841663504536623016058393514208128084357168049965604877820231680 := by
  have h := step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))) 26102
  rw [show get s43 26102 = 231612448029353841663504536623016058393514208128084357168049965604877820231680 by decide +kernel] at h
  exact h
end Packed033455
open Q7.Orbit033455
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed033455.last (assign z) (Cert033455.linkRoots (h.model cut))
  have bit0 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 110 = false := by
    have eq : assign z 110 = true ↔ Seen z 45 1 := cell (x:=45) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have choices : ∀ i : Nat, (231612448029353841663504536623016058393514208128084357168049965604877820231680 : Nat).testBit i → i=45 ∨ i=58 ∨ i=101 ∨ i=125 ∨ i=188 ∨ i=220 ∨ i=244 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231612448029353841663504536623016058393514208128084357168049965604877820231680 : Nat) < 2^k := lt_of_lt_of_le (show (231612448029353841663504536623016058393514208128084357168049965604877820231680 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231612448029353841663504536623016058393514208128084357168049965604877820231680 : Nat).testBit i.val → i.val=45 ∨ i.val=58 ∨ i.val=101 ∨ i.val=125 ∨ i.val=188 ∨ i.val=220 ∨ i.val=244 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
