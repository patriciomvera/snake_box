import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,39464374276,43759341573,43759800326,52349734919,52350259208,28589718409226,46181904453643,81366276542476,151735020720141,46182978195470,81367350284303,151736094461968,81369497767953,151738241945618,151742536912915,310099059052564,362876690927638,433245435105303,433251877556248,42685992986,37386885304348,72572331266077,107756703354910,178125447532575,72572331135008,107756703223841,107760998453282,178129742630947,318896225947684,354081671909413,389266043998246,459634788175911,354081671778344,389266043867177,459634788044842,389270339096619,459639083274284,459643378241581,59379265671214,182524567982127,59379802542128,340889143185457,464034445496370,464035519238195,72576089821236,72576089690165,138547324489782,208916068667447,68176969437240,138546787487801,138546787356730,208915531534395,208924121731132,354085430464573,354085430333502,420056665133119,490425409310784,349686310080577,420056128131138,490424872308803,420056128000068,490424872177733,490433462374470,85771840229447,94567933251656,217713235562569,367281180872778,376077273894987,499222576205900,393669996810317,393671070552142,217723437158479,437658516033616,446454609055825,464046795100242,499231167189075,446455145926740,464047331971157,499231704059990,464048405712983,3624840776211057328787723587672,64700649561,64700518490,68458942555,68458745948,68458614877,307102580146612414585442398,248518890786911,283704336748640,248518890000481,248518888951906,248517815210083,565213677391972,530028230643813,565213677260902,530027155853415,565213675425896,31947657321,33021399146,31409672299,31408623724,33021464685,31946543214,31945494639,33020809328,33020285041,33019236466,22281818227,3664450022650534889795930886260,66311590005,67385331830,65773604984,65772556409,67385397370,66311000187,66310475900,66309427325,67384742014,67384217727,67383169152,60941766785,60940718210,56645750915,302267762492004626020765828,274910391472261,266113222611078,274909315633287,556419732115592,547622564827273,547622564302986,547622563254411,556418657849484,556418657325197,556418656276622,538822176313487,538822175264912,538817880297617,279308438048914,266113761120403,266113760596116,266113759547541,279307900129430,279307899080855,261711419117720,261707123101849,560817778692250,547623101763739,547623101239452,547623100190877,560817240772766,560817239724191,543220759761056,543220758712481,543216463745186,279309511921827,274910928015524,274910927491237,274910926442662,270508586012839,270504289996968,560818852565161,556420268658858,556420268134571,556420267085996,560818314645677,560818313597102,552017926656175,552017925607600,552013630640305,283708093337778,279301456892083,565217435947188,565217435816117,565217435029686,565217433981111,560817241034936,560810797535417,297428516916237805762154685,3723878398533872686337485443263,2505892906980683546660780806340,212697006996089609019136858876800635083,4864100920265314513,3723878398533530390769667051731,2466273990019768437023133438165,2466273990019768175309298045146,43979001537929671774431,2416735833167915194939288752352,276875890917513796510453993,19148892559436573398894741836927212,34831632655246777520366,19148892559435539786643699604951299,11463846312403340776163438174177893384138133777,2436538037502888989452999004434,2436538037502888989459441750291,37931045989389130797333,1742457076272376373774558372815879083135257,2337456889275198402072368681243,36455018197933184127261,37045314008291889778975,37931045989392083587361,4125765703509086498,4228957935152711777028874834212,2268163680767894783956660654379,114634297644,85080409278156757989700030698426601778,12667340543838663990855946160015074314336932164,37930991605309290484040,105504411977,108812621969224267347792209,4486062474085011796,112483799381,82955899222,111413072215,17525982839803295234776373718946145,113023684962,101210689891,272040779628483008852365670,112486027623,101211738472,272040779520339435672375657,2535573241236087290407286215019,113021456748,4169522296563682141103287046509,1911609144309572040648746340718,101210296687,3060334074553449714211733901680,309521760131528172886528370,4053716909857444211,162184071833435024332689505084498415989,33208048925561006494073,2535534550739270582694312939899,110874038652,83493556605,2169128471870761160650563424645,2535534550886808491091391189383,2169128471870761160650563424655,113020539280,116241764753,101209510291,3458898668467163540,309521760131528172617109910,2505891698054791865644159373719,38075268793209763008921,3495149591802810779,319162319768746440194658716,319167042423459685991584157,319167042423477280056840606,29517529023204852634015,29517817253581004345760,29517817271173190390177,323998613415072910710804898,324003336069786156507730339,324003336069812545592398244,30108185121534821667237,593744332591529,42417525165,336089347386791491111817646,336094069753274360757031343,31583672463447323906480,31584104822205691007409,340925640961069163683058098,340930363831959589640278451,32173968282603196322228,32174472690159508328885,43388579617984232886711,43388579648770558464441,4143681137921823163,4143711924516000189,4143711924247400895,43978947494734143230401,4215747529126515139,4215778315452092869,367529978328339607594734022,367529978598566581426983367,35421207775308377756104,120960507810249,129756600832458,116561923903947,116561923379660,129757137703373,402469848453582,411265941475791,398071264547280,398071264022993,411266478346706,402469311058387,402469310534100,411265404080597,411265403556310,384457006108538435426783703,384457006108538434353041880,384457006090513040727282137,37487243142355005411802,37487243142353931669979,37487225116960305910236,48110946171231213261278,3855521139105272288,4143751515256984034,4143782301851161060,4143782301582561766,48701314047981123604968,48701314078767449182698,3927587530309964268,4215817906461676014,4215848692787253744,406215605132538870822867441,406215605402765844655116786,406215605402765843581374963,35421784306439090868724,35421514079465256784373,35421784306439089033718,200134472864247,200133398598136,472847183614457,481643276636666,468448599708155,468448598135292,481643813507581,423142632912737698654917118,423142632912737697581175295]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 10004711583532371930680341503325808546214771993413283097476057535731370640074289500448684172938237447822453670865861154353544156253548706844644936351833893048676083867070876983579782914460297177740633466783053972563781961180079872160056931774405972780712489444039877469027419768404757541395188553120513582720613920768500958615465948961753548421368278813626444674388585715576567430171852709820534624415547503812918327386906900921300231011715155972716746212528179692674571822578556295099286105121744031946525018569098082803207491771335455941986870012338930059909496476663478130952786906486421525243366822783585836862703454142346419909936201673497679349728099184774895850812755430920856507608763801144672404035909356975646133677166338610969219721819039441607339754404952179234363448077467833418393500940502927844029163373565220147239853765708309105346621888465456227630319597918571863538307137784087939496439866914861866536663107638248107764067997489758533884291181024521729557988941863157896560062515590900335910838234854052858279590343347462526020045761952006307663663529516133326343231680421607692754680816369586215722903773924169434898899721520533746009005411301109767238414311505128634786011178869015669002593537455871022931437958675927240601016356854064585923124146876917253999128453142514228586283474039403461994956960627042647642512267593538862397433005215469036166567655616830542518384171237633874335275645359106476144680371088547713132989551565743566771874570619832248905368047715562094186282654957425113005642300918209449489721784673751617773079109810131103130274111809837304021278838230059230234890826963412940917014819651775164253728130631530284363426989453323668999149119101003563202735137997995487144316658907667154856609228036722678531754955670280400764504359768130782307024303322388522289413686051536039631809138259887620983281350158431244792272157402766386990443787357105958177089712926690534833478623088535582012892369119218519883567350489860972851859417699598966287249686274619576921646674632194033962933830982332262709633418042954332377349511119982482483467636796895774951045211340590274293427710763928282857223010919791308847095715390561161309983622445760487016770234835139385711578241792642728871240356017100254049380725107264588870399711744176680256668040737092549158952844014309524724304062246832289067366198523769360151053711045204177781871061234433159891812327411985302201076682033724730777306232806464197107574192165790349113630813703197298805304111330063783817181223935935754407471353705540072009281178891529261776040267722756992421298073787578651873263247546542419897347719541844101976384273743929894515977735081800013741197234469523153446647468975352710584679846535347266507117209442546949751559229859570285323787408714083995182627684764243224941538349037329164897825520659949347139279936716614075161451793237323714375813568510242724720784615579916314366127612490113159419153992145265940278196673332927027997668799618335202421995997275939089664729675316545663854119006941248460702503033738091158109041943618349692470572027964287071578645280218242888194916736249123027862303017350179807129194609229263278659955745366387740062836560604754537553119003313577972820322963642280241706896761077294416494575776206112189696893462000387550345194819486682117442246114223291409410796250420640741177512965079762781989780282214858791789101908259887195837550330570374089486497788102405380104976207185147550064244287112878117501926176164299690389297400006655468357510823885869807044347864088446123504642001932368276992426557269019980780641949637647469657244198048961484714408468867558975615020656425857406473221992001143097708167138642395001828682122587786997165670357268104858579504664903331828394886092857938732846620752359048867279284314809546653228971227345776696057884737194756278738762922251350510067725220974009208854425346977029079361494428558185382889863733434906266327138391292630220763505230179608721421628175130903312257897720678605392535538206905759269794730859035356205728482345003958207444340092173101318083128450143882636766955849121794)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [423142632894712303955415552,37487819673484642947585,37487819673483569205762,37487801648089943446019,226525972632068,235322065654277,508035851194886,516831944217095,503637266764296,503637265715721,230925093933578,230925093016075,230925091967500,226525972763149,226525971714574,226518455521807,512434434576912,543221297156625,512434433659410,512434432610835,508035313406484,508035312357909,543220758188566,508027796165143,239722260697624,239722259911193,235322064867866,235315622416923,521231600554524,521231599505949,516824963060254,54014336708352823988768,4576185049811194402,2416724952245224838518158955044,4558164046441222693,2505892906980521384058778161703,4630256830222438952,4630256802035929641,2297896006657844082052572647978,393640733708844,115168154157,494823455625775,5709649635920062280547931915767385531901547057,168167139327114624859124067842822672946,272040334474329554904846900,305895130336728668459373110,302259497341767517108802103,20284756967689808503898857316717112,582749216313915,87049890856572108216078909,37340335786282123170369,4576185048468918851,261159709220025824889737796,19473411088914122261849733057352263,166171187616183823482857874237071888968,309521760131556759919956555,110875218508,79794122149425116526809680,4053716875230843485,111409926750,59622146906760527680100,4197858474402779749,13738636654863721368398822325715207318674215527,112486945384,91884856085092906186183276,309521759789261203912299123,301058836456195225305223796,301058836456215016514523765,2535534551182064515650640188031,3477168184817029760,2535598631629958419789272519298,33798272643169490899588,93546319690289306175069660061127366175378711384749,494832045822639,960869737804013531109362856131196479347258676709855933,309518217924313865796752100,259947093583189105867461373,1176142816282026814496315390481707389457160,2436538037502888996056511517571,2228549598922160290212132721543,921974065807693872496899046247333717055063802698667007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2250566602895078317042571327455603607736886930284881855867938718973257374935884599840362297182690133409139738871483445686412147064038772672212246914412071381590940065926243832045804599295125678306667767670050783906837630366076565370948571462917992167501738274178220248140732364755354977237334437955807876366567911263720302497663890576080500067182417413932314283510152829625540968277515278571947058471884601314944232072287783971603323252918953669886535370827331526825350021770443434102873709623028778910946598490542730943678443714121620757086029068844180068413472742827156301813619900320441190883097641185538467565727369839969413971478185765652060229686079883399672242995167716229543105345801173819678757936111200443599275036712234365676517889902337812823903515552346678269256166217458066022226804729115538255864610230853655060209540521212591203741043916081526580682115634291911073457609251672352519108136377532904125153182803063060197417330020564697480349017926408259737903354554316389249029256836555234744434868151579681104345688668591907644399718688646659973533257183984988645660494283792146741822033654961062832207823414767823926174897246406479837152552757589366479598468755172741270734135250754103472307004074270548693269788695332874639318325421876381524605877481000965899029169024708475873906507864446059157008699831665898735047301472011042225601848182873115024262279432910367640015691682831636534121505082651930707640203498179978654803751196704821189209587955720313301802746979329081845816317824738516112807909906957954969454255319834350356975006600072479933354625341216713129231400556514864215977876288839655157374781828514249258644574528543315628781279885996155243195160231752776501006717938036123884052605114826385948980918557580899022997091412793817848195353784819257839004263928148056708548444457862804789896657483044707996218416646694149224339509629853380105567362406375145535381645097374279644964804673983845235111323162543252442948822643560296467377329995098473933145668340977616386746378299278447117564692588738243078951485479671826953299102440154242099738800106167797285294247673888171984544415160111649525256530226726133752426884700104192732212299980680933324500101617992325451783425570691071692322462478195440625328106292457604905056519661857358056424142057798462542182548070197213250165788321914325173712151328954287926239260894562537643259436153592900040275278418400292268863634958704355589732812756580397857376064099606797381783052027464741764309285243190636793647205703696770046825861637816699870271014160283784720434408052052813175030339648604109377493311196711780504160343786068599941742580150895844097879434409921458198499738065458505303754552425617870825181245511011970943391148682092901480029529599433989282841827708356279761902207839095456836357793113661345570127129503091075319779450661936994603804356355745659925654978672672085146058682104492161557364448130684119173345857102997024801509757750228828549374283581735779198047521298420949781090374932673681146127407277288466907654843643641534634208506500140312156590838137404244513402003430)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111950074886,102286267399,3733781919438559667069225145352,696981374102832885625458049498727904449545,2535591376451691220324127314967,284125610047548079492371485,31437053366340579103775,57555030535047049516064,301050571432061097470530596,85639795750,37488053876061382284328,2515792798746638348086051738665,18580915698181211061291196303184947,37488270057640664667194,110875087935,15300214778698139696472017964257065392072807704047283517154863677184653975035786171739,62617562088279351893409998482223744720642390758613469206007725680990297687996408455297115455297754612,1263280360872348931860304253391253748848127]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 62636129796638822152244616493004255563570335380580658957434522051205915929094187702216883981908235801390264253780196840331975916323848861402489973058721663436164775483180406188019427199149138380253030449293706505850305723939618012632477747855461419458762244306641751840479022250079281188648911698327222716073362927731938059417051536473890752586113121219507568136939367918051859143665146341352107381096651878402431211761271520181134311808531987671353095527528576500677169517480656578765336148173715099299619742891062917378081449946167034553065601267593543573264255666058458287010280520209126016956217394428544466161038460816546638089428947975360112994800286234828199004799906448458970662048984452834644391903765220156926276162133211913513569081990604899968087345659007844313059283636831619016655333151327371047154119192851697193369015927011247053311966552716741590890390888898860847830757275695241842088509586204005672416923240259760146779767251498272618389351900648052173233345842652594990593908309880929239998806617264389604923155985068864190217410989823871454069291901219512337551826565340918746208506949642274240736071781853334606698076992524762528815469958468160876301246807527311705253001213143791775694333782379612317145163407184992218883405404475625866124140726486371414355760135728561081532018077041007837968839796882251156184310827762239765231448966611787739903512577507630109312217863211106002236307216354656565739917467858651857524474765660646982052876670341206128724320289301070134697154000011619095787992903811740760046762837942570273835012149542133462613602893657615544332976093847627064786619848089603010350161908008240703279535239621206420224501555637311012298381699126656824788833407992672128240933465815304659189767279633940496169212995059781961371897968995679639292159433662192578429767189990209411263653613244418604516399143405309099783379769247626088981460219206252281244273354056834750894895528639856413717629140045771733452276240856786159070001808077125153609021579271680004093508815300677058487500642889500542992282112145559991864745930460096120312974695130062150372243938425586657120996812256198341568635417063094982259315660765532393780757868828313710677144899016479498737936001881564835251878867731287307101305673571497199823697352904383110755643977006640693651257904441780608150692174771802064172187996851570480036555350452642588913017518939199420472505997791798958393922279631352812532174775254431249561650074726361447162456808718972828017726430221584990569259307876696506043066929608623189944847567068624085665894514104327338487674698390296876933411921845462686938628835499661734593794201104529707269866187054768244695335004411995867978567332089624566310991819864485472200889202028186451398492013819351495331010236548583566078233667590702522480427889771605657904803566327396694189023489557730)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [112545662215684611688431039505158193690398780167722,276872645155406298405279275,11330134407987765887081748413869390265049552450,19797860330011340972180427862873669,166173459632343878442533904536698492490,2476164209936876829002488419915,20609394428880052121035679034644046,2238421686427515889659717719631,2466253435772510210247447156548,7552883404751065553351622914023660878500862411075742504773,2545510612211009136993910658886,370281917825210215280417046302064339469311914488780456724245780306,110339462995,3763492480381300654498920666965,305892030851352323889207126,7552823540180803969268548433325425026001391852223521003446,276875449492844469414926301,2282700847179826853411425271426674227956465415889492326359735490929849156943648760,3451291180570067567152637270514073073528806949403196840767718987044863]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 202701067654345098541082986736348659290530936701050187950754538351217617602576170063704104803330376290384406202184365121195591701159747699417792095179395191740396775115665061545995072024512500043915598112897594629102498261419870407867771448602417027657925078875852474582580170427849008963636225228294222190832124126589199916237587134341907203831574088204994961280583002096450067248627589748901883525773061495073602684654896378923252391838650580208221556395197141574032490696565902208855992393442140872301120400699804142712882702171543262413884229824035143458219060215020590484441508276099545248116713467173486040978319706664776286671235114977396755478184976271866823915975157658538675725109489848046572537716948565498072936352226485628892983795799001153345792044869023059555725857915903698927094977584829505755092103680942901440583816546617170437388390459112012602440394915023757566341325042899020179489323701461622878284118585800633866729081389844314970852247034393317503024140058201946579009307625992854648344382782146204041601482649017953384417704469263996980984537589523654196467441300251760590829572983866762529163172325545289775361369011834773093316620084444961999705518655799497811748964421629078513520015223426135699125237633548547004389760607379685461142737141060307483840015981841751597746949132313064355263058560173433697816524247758369298659130676243354136704379945682352353894626686460265096897166419713109722469351549947577704605832474124300412312191479891796534082499517589811373616249912522914010393993546260112873398313068365214794371525530128275939447916348807782730596184790941050861565212968024110011185671121461385782288761363725594024438193401704521489897072308783430294950081841838017232484498629489250454661339541819802826860698959298483302114199045033668231588039328959777065032977007049615333462088887917478693763058112745054582121651942943120356308681997195421877102814048766521151933659501100169667219747414724977558897459157281678078885792113912950786370232653036983889797792269189313354278979153782357278897391047052884179072364754234359499099155394053658705990916869449116130424861437153346138245895870161987717657830170997339454825154292969099528768674400813412180926572641448913650557598368662087253131032276511605649354527426254156003264553262599533692701964561787822549505833807910280498671787397974085032946817916857562909777236199916702077945805996661365184906376052870543437300299717322659769955318084256127577766777006849623421894902955651954181141849457288582672191183996660806122171578145245613218585595163689586226570580176008720235702442929712402803462463973969654237112583830773343099486672019095544556732227613261442311127665232500981614994187732086818174446733393575936005918754978755375726763474785126362974729579793697970886020404)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3169357424292756897252252850226,297423793883118828311484493,3050424501049698376993331091534,18256347681333354156123599628343377,307104498662048078444533844,27389459427760267939686253304707347952590195875673873793074774908491012207,170161792617182190251027816192626595952,921975529807227023101151872643995537547082595983858004,3773387537181828752553629456726,10571233869930082843898540695890472045394008410,4269929278685452635,30911600544032522032320661206931807,50021979260424603790166876903616386205487129451457556784159079,2466273990020200852962547636585,1393964742453347264449980479021384097503596,111410911597,3119751561396466806824578521455,696981374102832885625458265680306111256945,83162109134719197872263796141200397872541187430486265131309440,423142632912737697582258566,25151356648452781277227803432655239,2139420335421424096917827754377,25151356648453666738968737533434250,44126881884844504324493,3436676310010068401093435333006,546560334653590669734719538038078928175785538406079931783911190684129726428990485978352488401159204247995,6899390398053141206331872225916958609587823383308284876845622205518127800272262374752227274777876311046232559,15543174389213187779820641866941936959304945408515856937088622973256344670485686852095]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4351474799714552801494001157213704290416106262396451410721940555102254956267007036954763547945808870404203367639043035826070399299191445684310949302744174187801636078720995811075067142080515899240199135537089705509918615128279160363839015822589538320256848345062211271351112146080633588989965250072968366997055731121785564109948819708385525112689375269330836843325867063611335695507339075503215498830391741960183872881746639206609574385157702924386344098979450925219390462003490783423555038141021466072674585851063907944916657009470733873953066819827565560116509507321053192945987991627030258530486376261125493621803982827477698059334884882258382001456778276725953948083188114498056359933911029921879825715921223233569329683122186295426473831819716486352247719346563713257102130307653619789254456966701491638736638465207996299545638991432763613446076491901280481019160489493309225510082129290748957771077127834548422065988675477351882181365013632935825407801008276931551973114494096309375940126603840426066690379584669642849006863375465171307819924204285862066917800921499215282809041551880595445414077573607034248977319024701167717131078101673927818499914469038650999418245713467304205370212631165566628517539343246109668401700689923758589679434978291469737251852899292920087787553809119795206705958588155288995986410202318132227420062883130529187152703260689074601057129828830174148170636758816878233454700695379470427099442670636025443386059667683925783103963244035632431655794175433349294135209822512633597227214294801388510374706865098615424972896901628732402249373065024390922753731185412101551887220835854107728460666545592875209090274960870774346664956297744949088003242540085685154511102052483597860411834104364386817364117008536605260946403605737300080395913499664668522780487591407100393229533449667635808023733784581322909020134035116134775435312844738124761618609403584222158381283739505432646296837596626070070452287600211416320556389237494734394580957681233313278892990933972517997109182701333478880018536199487461050024796037189822454906929441743221558515360673806328321081037428371345054442042884069119997044393480131711014760357500013290686001757703316569696235543862210516059933554237207232604485446102168796096751759497319847682435842064572013884179671080849173694382438456525118684693514775741546231787154084426069318699830126207072050869000850680495155079067456412688280416605929207649129728494734497805020232055741627842625578527741323824485164773351345867172366622916482735310428242656469362528400792226106807656010415201653262614189953584793208578246957342930397585948228303475616674714150886059682188900910451971717863732951355751639495376836939208828444010799291229048829055866551743511629052420196349872010354549068337975470433962188064985126780663748739542687623945075818699992779403166192)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [112545841040895344926177617405293808578454583417783,2139420334093006322031607290811,20528027064862468730910866336816061,3763601284147950011257085369278,261154986114869045418924994,3773388746107648353987053820869,33207976749237968673738,208698694055417311694596511597906009036,3675141829525674957,2505885650621626425152468884431,13738484157188062950247929627094506065722514384,25151356602514042871755059865263057,20528274693985169318188439103773653,295010370147117771402615767,261159709220025824889838552,2505862676308110847569822751707,4053699314454567900,2515789173149879217919099018205,2515800053482183685381704555487,36159041524856930376673,4090296556919147956344774663139,20771693319789193496200233843039208,285340291485520676538063850,556420262861803,2535607094701117268258536201198,2505885651211345840745947241457,3477168185890774002,2535534550886862565076735368181,3050424501787622185336264334327,2535573241236033247208534973434,116242684923,305891440032992456541346815]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1759029724000847435746600050933961281215121468374399716687383488334687076773011378992555495205403744579141211143025216588068042775800356312315616413287394670461991534013269797528260779350698799694201492238403642513263573196045593027939189961548877420966905059089726854896125866630214545846165278651984519058594289625166242001013600501914413892755185786633101949104854864078402202617613554746798367044746105660641848079655477963925572195176274607100992425543397502958695520402600964270938342960022965155506115552497691368341264372315328535617101956246831394215797730374098336556584233023123357790578258355943256425775879964881855369654447882380968815215271668570265929075395596930512265182276379355001439694858534635020715924422951682436446400584251556047300485764125029369377838718433176607891090677316647604149418357830051358018849528625585861550007348605587643668312672167480554474697121285136968426152098418938420874431264202105885342757262488833593747621237184546151652303023083967869580815043529129922136835827456886180317499095204073405357133279657402402656986900398671768978837392530450988064146110217255684905763254720952373541454543441781186001208363533723596432383712223303356675720881084232520270759711627567435052256441555862334870418708487894983068011219209388254638320210619136847753828657433082922594759352900225252913966756550049367074318534416496597356619539965996808711778293481601393989510805721383517551471492179725762861429899095023669452687408372420034543656601236581895369963263776233182808639007986884957791671203490252323551774158668670257755166410350719783767831473516305206521910857422099879545624906423057145848860407549632704420221372147362709306057167940173875961305762176967247734401935085654987610971312977403064325720451181369324746208069123442948282034242157904996808217017411989307948198817761438719312428273514429280446510092638606692228338265854785435627766355672524683337774820389443418281806473833026011141180653683744010532951692420514212130364782366881366062439224087826805955728993484561601436399589818904483192316209715621235303036082862116943226480251525666393834986636391490685655480416213348447484049148237996096420175994056058158432189598688324591374311648241609377967732297307060921431286211498833850313480271089765351638189777749843279434985928450560862611132035842525462242002898164269219411012365032289328661595323889809895113148577863880779749580048959129591347770875592811083333694095777344788736091938889898124998882471747805470459601849535332573796313076835428423426230730812481012733062116588983487119846402374075244406896271106296582663137656228225842348791404696273900612627563926025141863568147109675039956477345316001308278750378275277956981946404846904147564898402524655434033928393720591781285366173057098199574729373842659182977260404998805457868080139302328602109)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [309522350535486504961481728,3369037809536474113,27599445970499892845570,25533122399466464025603,265991427100934532141816840,2505885650621698280418381306890,20528066691043021412123377729674253,37487999839462923476005,168165597447988528687784296075933129777,3109936301521524854325854936114,110336318572,2535534550886844546280179375320,297428959638095574791593177,23041718623193778838602269887962333,2228558062140731386156382821598,2416686261896018120991195831521,2416686261748444168401519418594,696978715322273208258412645323985182661864,2515797635040284674555494309098,673514035216978706449099038122454020828422113957027051,1377629857665777546056393439132268788849904,37488234042038052166936,4161763684406009114,37339507038185021807984,3116862621365706100,2515789173149879217919097970082,81881701796,23041728543638316726492927288286682,2505892907718823560785137901019,2476107384224474260748643507678,494823455759840,309518217924318261964447201,1377612577295817707735535316643519525166563,3909566521305341412,111411240421,86177914342,28042438110221288938984,8965917806983804722533321915009950897153154554,2139393735511185351965554253308,2416720111819003251632562544127]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 330897623026468534916635346357260033623209787611143147594115010200081244371116226158266741517476717225504709678918099636758838520863249497274770330066230931913765038264709246200799626768992280591677848075732610476515742986088137950082880653300774162561253088281217677405033399864336652228932097129772513456978543029982185863127568531177229666091757167648306813008810967736923743195422368686767104477123158567994732701166041080547195543735443766644389624962532038812256558641839285660402868711714796101002026964915567806586121716247269107232929782458992381157746758827997963958257862273333770448573899498890326020353722782942650305282941626944540575054437488116535949832212360374640374751072090947198639819103914749920706003606621722774693016366544154744549571011328615488864654147642985623489293349863028806582322071693038494813492385229534153282464513042876921835420956088002201305091447217224099677221431101652039121605831825374715973163042993527520752657504806223863094793680062574277572877891820374291488770018790960042160539820792151767185256410132635056667647914511035827149464663232721257268762966983230214198897337491790677103725435310266321222509467010609757604327654951800014868167732861716202047089688107358905056599978873963734299742012362376597936031081892061202873724803783990417821802395705121054142089868252824170614436321637283532206996726935928478416603320724947389927617751341959316075344867294681983503593033503039110207143195494893271232224539906658743785744648465228602333389078545394027523782734554465274093720387601743529771359054236474848020457715961620694069268010324355136491727312803753477136084764618760666163640185198051962297959672542069412327104498970942372772793254023159269976319682445503484087120058441662434918600157608997058767726450500247058013345160448448771917580077941785944081518151896062357127052705557836063995356267233647957794165061320481373873422495052901866456512537416483855203099514108533718522355301347808003494787149251764885338419231609197514925902466001216530942639517405214783608685548523376795560891295172936484398796050997961042968450474730776879266654961010843646846136943274048854387420102879794577652407594946648427470464117868387162479512460172196722064411965579745415709982565615363508609081068341030340845566035388680326525993849647137576153466594773095150791846853600109164574484556977619889379109845522224703606403836053943423887944486575633616167534708263797402505393734194135694185715171901122397779687572879547878326047227115913989003930829124009365643009034035694760035886704705203348892403564834808569521994576866966702902122207644364535440304808917375169067034109026116528737122133819884425074566170040084348461854740163382908940950117925168039324583268074015723169144124783847503550604407617031499811822443301604318550509544851762666800787922486363803589142168489136662202687972523092346895721813500141733997467923613449699909935849895364568871463572245563686387524010299884383273519755971663022)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2139403409131531649038405377564,302264220284781517201022493,4053730089503628831,1393946130908349613678200727104864604036643,111412289105,94767062610,14929527348206464823755363547258476,110874173107,3945498561837080264,14929646220678251723124934636904148,3733767402144878424183733362391,1911609144309572031850233601752,15416453750845174048259306918649563,309513052259448690256649948,3909566521305341693,1673887174899066598792008474401,126290372093214568526938575548170805036,309517775202462680950513453,2198839038569516849205227724594,17525992734859062564842389647302458,3060299007143878265344639770427,178933418307653570903842679,3050424500459384547833505521528,13827975677488480136914958994557705413433302905,3387146614605106005597967556478,1094453778301142011957551640682697943457668,261159413909768933439610766,372358007887384040822153104,261157641148831613827587985,78930053843612632798954306179626668836980873633686,2109692844646619476105621675938,1881896164481525347186291679153,218839335621240648465555382,8965765349848869959479229397745537058684968951,3116836226643402744,268413411711560619584593915,1990801033883547054194610020348,309512757039468324679852029,16308632170889849221291531014119423]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 25662360794769056638171074408056388469361583498960286701283888591530108685445246033023306358382658833157107415632183033246180921099382074333199660807368527572408871543024535358177738004225756355282327686691233925342487492437374030807292224343901115554291361588681365401354740714345472802349065427093316968674460659517551420264589623746406162016185292849081937696147528922345624655641735085050803887141480350360656346640243797845358082185166930090641890961975829040566876485219301145520755299566183028907590636952357728060178368550289857859164434717260313659402190745364065437997976758198414788333019835973979378778890946466643841860135000548594816464975495607406233747575595821948097458129643627153162800900126278333548001312065308388285606270770934923565491896534402881292656151166337785127689854830556199301901367026983031799825219334084823960531150750912196844975728018201818944767145504881033531993614114353234892504178636556789864607057156609203552972383045305800841710300336638789532006174213009611898452171765195712850612871947225452859243781911476192273433043691363068144154494777957620194523549638071920257060663554856482779200201360147721040932435537158306957501132738709880896516960775603720632969766309358458294632239844768219869084317705559756055634663506301985341143995841646063833149499163830300459778595822107748107381945727839555106701488603559248531259235033455542948281383395588527445844286908908567683837391576457310135648640104427398731947314318513778779512126890373714813544478544683586599621921860714177571890771749531798868089079668260262103126211853091609858817750599807727601013810232432561076504762528251410738635426583314950015863479556715777954325520770628064117149905308381017560243139097947502928458720943314897326739680872791911481339677902403990593964340720525732828764752941022502156077760010727819016379846969264031550476348922272239547633518397363301975565727084694348654910649298302491641077392044850906415983707024481433680609362944947020606141905438610666722122030137168940301950640401762940260471616295505348263880861480928089777685098017070505877778593956558021765892447169900780637302438423036739576931772976975928942533987255611393504194333335374640974495309804055836911078922092078362477131573959675815844203562931644659452899708997856723135425727798764852568547304220662855414802960885056655659040102999108704598975477586502209384003334920211308408647082942001445822677960388864439022351114244411838815290709767874190842510758073027211062674208084498640833859683720781427750537141965714750942319861434271608033344464570454468947969193522867647039885513302679014160521035940818023452384051836085081919382629747270126388705472724728783643678057548245917580925581637047819291616934169697175546081863497680008809767164716689950828086614432699084429708293403751814879827145558748317111284248083990057844468566988755914953048297485250714203826474522003191623727593947401698)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [73447281832082688321517092701019841749511578198074,27748564899480122982871284213555274,297428959602000800630120525,2265004514635331771659915915425040486932562,75534474871619736844635578599335366627035358279863183787466851,10201415859687953944376747136013281606034132127980070412391,48111000214426741710952,1094453778057723383725491869833182237073514,2505848168312399375729041219692,17282197735385591222424451862405235,181847435677288557267974066391226655362622679983556767514230844758289922957446,3927352205827088535,233962059017874468894905818859416068250,4090296557361923859509697781922,115170058404,92083560613,18256367485955687388169717814436007,73448709417381367367019467126107221052467791962448,702421235050549459210682821827943744545109,479420628181334,30831451533064366591316355276743000,101211414873,9858089164411785448143861926600110418843869538,19793073814759786220375276280069438025801802314770427321379248706565862929612765929842,194971684350024581261650980478050450561921499699381957377645120496204289622653798646492431611860496514013528865099774486074532351]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 154877182011591088753790135514833000242800900035765945318998131817067985875965090743497131441757511593549444405207441835048948774240176969522255071730014456374474359265034257738950318050103830828871853147480332294611684209574586122807658270562878897377912721336151982860034036900066599658511842708267119446772286642247844405845177234734570138174909151045581931296833370298142662348850868075986648222615116529880299000350053942299731595059800040766986970302806961526410719931896507844336547945643686349834680099570606099460188527430209815622613895546420646676903601082896154675046969894902677787932381128697583541327442469926330571193482772474858987620506388037784304684675180782617949097691199509759893547882631762414397963664115569419053268396837419005762632233409870700426256960115201001115283780687952471489954759523850234459905427757351097576202608005309101330353339256913603482607918051100083528332701599334882620802219592695260031092343184105746263728627107171831129894892548821472339284878019023542434657847829196860570063814325578347575334477318226968030653933000865666542590538707842901812979473807236170652871963089157372604738693498895380394971290660352053075024386668331911990585194442801696228005520833810521106140305483316555530166400986798267802239709891513062920936527513382864844015784898485397056917315892628633948873346054354411419765974568804533048874859761574661339003023935054140358119219827032197066816997392364961646447911892992845034236491846434206284705132616856456558644481336366373332630570459946872929790420616309187703369072401510025601430050764003571263359775990348170957552327940688864539520496371109213331405153639495055062272297267160226324613813726734440911702995708871988544970530243414134196523076165002992414970763698607767471109914830360994649352213558354181867378965241582040006894464762969992664159278465937269290405658882037268990895064004463643577238213214199633056814415823522823199999424907004289796556526841683692105879180585456881906409942519604707211422412607922372434337804262593678072241712416623167773368460582977402041413378523568521106520843864344359459512526778441229217259351490087243168734999174405860158808556556253081342976487157403186918367177080308538124992135005782858243385771095219156230641552602315130850553445622601605029616678003048919941665544202342963341370557518486970412679327901871646916785398358063122645820483282043712605469168961239239635894438245588588258079241436359981813404229046771640358936436061487626263880899634051228916896113605100949858208617606268265808752639488985481317603463282593343647986961503298714889797412948267066188956665285309189686034354538452297870100763949722482389599393184230143890372140297254737509452003826206997597664483617881855744106697599223918926060887703308318214071164924617402079714586740922589467112513233853382122424589492161664)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1094453778057703518656423962246583465189946,14184961830556341838471126818336497697660019260,27747614034583590607737587694772798,305890997743625403919835711,2069064352468976262718457872159512664613446,80426164181598482944836694404403700336,137756030132854936562831480409931667108972053537426,1328611916134991072830913769703876179141272,14273173885167586723653123220697379371403977370,90623138015123723136845560424795198204209759789741,19797771191082780133773751950123696,83566295932014002071021745143754881537300964970951195113071287,188768631759036838933848408904027218619,3837508939079099068,137390788990851202026867787298636045484266614432446,87787283297,126947837663289957807563620,2828579462211576677,15659882298307534504259040665019242,128285431259250336408906589986473550700,165508683246398600224103450845266486130,20528027032222210624103700466377588,1225138157691293307616834819352087615644534,8965732679414518473888977726101284763168056318,1600902549087803079261548904777396810267158428231259382590698084171850631231087615]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 575429381979695587000692284182900202676456300350667389204543662822675363810711314394762829490225614376192775325899779217961097864234559616639922784634289290934334666834703506197083294898197112317882050471510491453874792736504537739741198480051996120853195891266295960107519202692294824478107189221199187356925406826821289526507365305859257668546074528393068364764693207181256299539236390466127487759826536342275973382990673212357285914554836849066729778951914573951323486270403622184623952373310349893127960035702892305695684277087470985084884845586495979945886029234077961559300495506068604928721855917819415539517791668169673959586766021693980341191289357606437799355653347226692980413753606778365148949928284619247920362393996537802484004440706780951512891247517890446349596958106938738734964909928248001713347617016412256006592172235310703773698630880724815492038565590065187059496128788546962256592545038226195325714884096044245792907325687050039412479512306373939168050238674145001590530253624993887565877749543549672337866848599922785327548133817124727525989505777029429021572287579242516277181667039164143028990925413552321687801679237255203363991292166336849773994205059490222661199524236695037064739714353442752453133841200932948052521268244971082944891253063541997904301379336555864030040792863004440737423920754456946686764921794692107767179304006601030409775688162184648567775101957858424633677701833241581564992281221158706928962868653157717347333966894426788563709707530556491516965287583681574020831540163392368126238252999870649970720307215624564788171971636637166162929796228567928705251290635276275109864200925681255281889913237915117244668706280996749136286836110369146606479757438261283366267985525581575563055277695610515825728361639477599769129403354374918378224900435360463635217971228242791120384145377276789033683428101586892599872841348385819634813257971729903967273411664311584916243326813090402753598690245003634572390021721651756458620518558077260181360047966107331830530481838355861078498563808152455560339221030426665403132950176943681698158728149087676509706606580144862165426170078186203448573541671562831650924123765336375463725085911828373486493079452655216917999750247613667088110324701910749089851657143669385764403649530927217589471084287730688773008307585106014046941038626980385783200877963925206864351229991923892995514408330458160902985508423538255029237702842832427806739614130389627384841581406467273167985591034638908329359563568122832648807044436815323543151850021198603574643837233973639677706507524692172528021761770716793284208078797588431397044612439528531355464548176397564315479756338999960955096528952573476194784576764987296844213139689540646768798895709304784411296696797886238651989485498909700579777534802984019843000832588644082522230064226877228051873836)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [77586736243,3837508939079099508,170826000877744846515599929357116777590,9318318266366666609033310595725689217196621105967906301052,116066324010511268015776898,1094449789967592587144650601330717063554330,102284043547,460609592719251970575705372,37929965000122960913693,301054261105141609619662116,2129499888374238560476279219498,305894982708713084797330732,2505885649293406934004113483056,353823858875237517687356427880002696598155303810732638436346602819,2139420335421424096917827364165,3070322219674024808780246230343,8965732679414518572924180868931706755097994725,2179039251644037018878027900390,1600884452046786001777167404658714021982125865286812974537687483545658051457754622,17525913495814445090767795497739775]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6925831290014625470595628912303404718547544311258801193069049704802930592427817482152788501628680561385228859409261337461096342964288861244779722018154141783883011516869432356782280720029968377880453328144966233206677484080730303982653853111370618181660699926989228511944770211121505538869456452688513763423053509903683800744246358885348626802904965041404278330015330002423445857386052270436340244648622667714384103746918224142676024360281224881183531225738055019795082898267472530066694105769793284643061645179382011994388434821634848709391373354557543142892549831011484759512180964886272734919927229194063162565426137698085213599994809947839924903432994256616141517764304397323185881455434382570725717485033405191715137669763491755329475937236679390696797877584937688330876529521053671676144143843461155250859069294846594554411737584224671728822275839119470131713178311095884024683126336499673770049996585229940870884047011123988979794767092498814949868758511294118409924835375299152196492076938467958010840096822250384112124437008731559879109784888649376093043220200008375277739885043762487191255208617093253258587928452401498597898188389969196029057174576777873695058101132871552097007278728580050137459523851157555757025138777086609979706841704356894101531229937367704198592361943506840864591438708920474767673294027224461114895473706790798995770396995856137301856170847734467427204031725917009949709346044327296460135686223502408149184296147053420269965830682629763604543704611242052814848539830953933978271814217873756666592499214851889518235133600714131528132077382089005613042911490081433931922782136400229877191504069667855983323642425192461765847861046849455799598559888534166868789862023680070557348294767048080194781052954911248603740323011776625411551025858561367198897644411129629621757022465972759719119877824059143165394656686830464719116814666638226386757850792961323424030271742931906701840992879940506376461565969203728902706259800330786258031113044180170164925559929050258241814007548290757544143107233538232248242451888848051641712557723165712274166629926658294413003425264016850413480598575757220144414903807009943947246355800036737981830274238497861914633246994599304698789757427264417761839586527427621324763054028208430126218613434993820651975651768719562864884325617106973684832838225079396509471660105958109244547720562724759247978868880443290820387956051708050765283402670711595455017900598225702433582129929072190989990059264752843739643655515358361477360734385417108121865039644226210184823917473496417700598747353604610886561142414359191290847047276074225722729252874728653883841749569552111024335903641916250732183906404505064511569284319620366712220357786410470774166100079472280522511204398021648528024925219408652461115143912222877060545618671809959231366190014908870724960792)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [61149761787264295569414107316995106357,921974065094070026143919105724235361428389382259877433,848831030240830,168831428895608077674620267096971683400,2416735828444972180940004959817,276871759909884336914474570,1546306885697102685923231683514585120646733,128285431259250336410059529085682853674,3763492480381300654490598876971,2069121502376488532259658396724028643092268,3724005336778040008708385941355,424454711453553,3763492480381300654496773187442,16308572738879808537840386295638002,268412967980779978542196728,354084893534202,2525703575272422441660187551739,261152919791276020952213502,261152919917387808855762943]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 21654946642125354361732227095671250666057157299036082681812928315263396348998497031247653804073140794189487189380208123866801778448665406681248241437556945456423279287298313199511770640980354455023608982406088898411213284410176769734591838452022479630588607139871117815552465341035360531449906387287084300229083092207929520908391224137935231531991440163872350096134456947519568399225846112184539982130482921133078572232954380365574907234911202961863133868113691992263868276329579952883900380238232126615259274750833053700396025648668647457837895303755982679628139672641457900867605964621179929658287119901971707172726402767771029035499012311084382673489300015737761111756479161275574259103378148123993016668126687582806270702998006603512602509475416333703363095441594945724838088345990047485391647492425066724554499317533101571717875730673529692435854243179505406415502590159301779386494681621113365398555625498678947550823397400137237305188132061144351216200529861972931486550926610142165345359476636678307822313931293154971106176916873658130434689231462362471167659522025561407846653520315959607404305429351526808382566043337547714301862570413570520841662805867532316511602850634657140013347766656474303299129044626380372491327692482278455092508769317915506370836259882177591618512438889494886018007187824897003284538794482792911254301706590602381671125897744871705995987055788878592622391419288908489038322837641115465222625013523899271429851416969591693007617955637775993873223006828586135387482384364850638909739468436469077197956787685810973905842556712000157978799725163470576010791695510269296856892817205280284251986198861343865131607905552646845485371846633936171784705837602885253139406457227837305907627446522671798731413958528204777408766803032734399715506570324385011247436672748593605601186384405823068249337813254610616504115600076462637367834522623012894423671725714756622955389504841914642771452985775737299805851853377173087309413884860715288285598243094446699013820717876448952851664375570982802505037218888976561493302367596715563768698059489276209248976044438568890167317513716511572541910362318517811722754691515549790976617374011083719769887379706690918117545707701824634361703815617765828298367245963919901934416034063420940124077469363729053049015130354863693960255599743453548328631085656203090048359790181942153779924723702601571910854807097162316657927800573493870870706698236441158872358087198825636367005170495318138600032260519928911720973759693428382868530133391221969411900586963677405038869158823806663434945042671962932831889779916833829957623746034381500254137955511623858540672177630375210735414487714527572362993209469224405503664407522404230440382794689678275842495661543835706239168565725972748326033029971079883516738437279080920470363362209099210307454189914992453338554604281927866053425414135408203082518188807459179005)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [398071261112364,12667825184362454675408380434668930604472870960,2109672296007027257770690095156,1911609144309572031850237339751,1176158099888612835074138722724365545416864,3405119383647627428,2416681425749585393138863286439,9500776307705674621016347356698861588036855991,2416735828444972180937588222155,9545552054576314774604110872402336631734053232,25152099518877025883517150947387764,3763492480381300654490599139701,3927268625224673654,1355827189622868343782800515448339161065850,77833571310097912316282432746587514415926128814464,70525840083318986578441534602953101492107021527437,162181475368058043733782977814295357843,3909460952888256917,23965734867996232295469232397202689072934661846700545551183828138670565827,196327410736141465707806905842454343794487688659176165752548382605673649842687]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 796917232439794726350022846787527555045602278574004431943559820306902864912733510749866251413916921011106528037325593650229878021760159231377115507757504667819402370239637613013260907650089297019827513393271834477531345049080926431106642241687575904849260214462041148656861179071177008958645808872330546693085632420461269133371685007115049532195116778616435378118128977419224662387035459829779145778120354420879076840121089526625775143025494077085961954887373748650888448348810597353885866307078448115414163677848061593409311350149307155182029498503921309919367455694139847869780408224386271564467409361209931770655268926731583873262050254264954148815601023248698664890082914333919195648881086314551314067500669577915646999793077728026638092102767515821983126539820353319847783508685160357824577164890334583547655819613217557143183796853813223410115567184200929708669470993142722914917549168606737267356783143526431820984892029115094592766794505189184164662744485005030879181147973560676988356399916585907406759042095960134072959474488728662772042381865629006169908864573268091030058795399058533047870644501945529247310575181736975949047357043310682778665364305691405445893496388577420795358308912473971727941528841146537371084927478883632964209269210494934440408314642818106679077639031142107823592909851680274629725567073949207317927055184782597006500729533317234885074353339128013115288929175166183063162423757841878730991920507086948755531217508889723734182049533907712451153849942095864890092448270568982297292094370912275405611508210323147566710425735549411129382213193432032121442175372111473387948810615013903726108383904740382148391613139137970778508281164926563565314500205207350689513403747577230332786814536835848573647679639604649021694438561449980849297428833484788016242338851089388739055797792877675065531187099598524635271454084017551536708775659186537607528136547705541026216176187673711116218208973507787437145741117679311843362310982137653903196373598959226446486550149098475624090152453757060730834806497405507258844507442074256149808553976500585848175003901924373248290999937505813489203979332801038715829968641356289708666822916657939336121399293056272602689672836527034224772787013330081905428542812202804682924282887617802559589373495208974547387913566913938204718362072853179886172079739519615904251108663982963812770935470562826002091119051519846152541027043793100853329024170744888882363812855410362330352564047817925186725983866873541029018370451518137236454395919110327930867770004374640261254927300981359484558550082667394447508127827392325934659098571313929710840852289321899409199179798407492669212716464124448540519753953490919873118899433771790748757117364050233534287466307050797839981258519257172664744144845270654841542068761635969249460556111402393212769685625421947792648537431828128213928384)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3060342537476944929570284120609,10385792149421420763507960182352430,2535534550886862565075661630020,538817877649989,2416730996874286876257057122886,301058836402152021991664246,12414300519346315372084724609755871,302259497341747719458073312,106578029281,2535534550296296488132784040683,77376122936265260881423085,1862083604882280523739175847669665714678511,170824621822420420857765284842412714785,20852822958205572092279779831622437,1725642298472486852526138173022080645413411298739942664882637276457780,92449479729548436497709257114127367769024642820926,2179039252381906781826410228544,20771693319790522508291937978461032,305891439258179782158494574,261146425582477993948654447,142239809849505344716025396979078179747,1165247131885212353133326788256878395829247]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5458902239125887410077615414712792852555757460528580812402317323125830499629293276132366167117066586414537970787233644264265052599068252883798614140311558328190154091373713123687565192475572830088860111521138798006289517058645542738863126386465077049526539680005692524612276546509808839778900931388292668894076128890490901766135390134600031374458991862109512648114646455449604451647087017147212897209738792779019585015674665512270826444822886652503302467790624627322074767590371690754322549314504937088324189627718184840944294596498692993093342249479365813359168864590697274244127114538552752386899733496011658909434388055064242209574724646767657413527361997343035373179335348171542043475581611246930293905584943245414191665795718593954788792692257230005286128068885975646730889043180759397473083892829957612329750232974481723638037180851808518797795080965801382075971147899580610301674008713523352926341637747695207522786565840424280092822478053313063292637656823763769931637217960619595390900203899000424411741685781726631913901456265726231657611903777565754945428127886661028278669809860562044736857435308182345607857592931624132587818349954664683045844483411561556901075098963036191776335543078623062136202583506397010947368650231095986169386583200128714487281557279346981621819934767669408662285906628246807192793247065292610971707260264580181059680499347855427318290486286875328034610562571511382033923367285902527987507144570276483557562796363870392605553655750174984632214932815668632823245930340707309151129222460932404451876758028893829635506373675147954733520202235259597490324885142884796674721892482291059711311224356228804282812323619173216218119183544551403771173612066957278086679044496394941153348822038740039400115122156173536431215921871685917291997707822288460504711961164724324436832481916195898715374963511145189789771679471630313722860569804313262381704356955477798694609817366311453123838233811532283905932388718992115848778029512908255466782906391893427446948086200740051895728692780261712340362988700823751829522285619266866919078764942222088247305308371511095459568740436709715988416064864318408387404717893508702298613359167111712739422217489406277705479834329584376653772935858151586170811849653764040968729708537865690177863032252808795088920006128196411679610032998669763055912873003122465468971117676284345088050232808832768544012893469869701280010152066960080412469889683047520412965104160677076962397957907782372436509033479034838928715608617514456122690532552521923582467302970159896285613130702497384355284044075622469893172813112325972795640527132281454895773289921007125439865317209829245496437692339460132981567755870021676127538939661956641181488752453301593409076369678130004503482207695408931925318102544198123313852006461924642101894633827818432233348061715337686082128271316644070049107185285981471757529468428439527165)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [420053980294147,265991427100954323351088140,1515417543865516986796261682208,454573966370951908428524577,719088658164770,264782796933714012692950053,2297893584083225794603953433638,109798992936,899408565120041,2466248596231732453269524753454,305894982708748269169421360,24989741192332542303904582723054644,2169104299258444046903465126965,379621155220089734597258296,264783239637548587123911737,264783239565479992329317434,2505862676308110869563276831805,1911606726310358880792832126014,15659882301934459951448286034930751,309521760131563365849476209,6081295530277689520181831168938090688098994089629139348614,8519255838524573899576574707510407,5397308514104563894551363308497286872986823831,309522350427347334933130392,20771693319789194270916149055728793,20771693290774384250241117563006107,379640048090755726146710690,2254171970677875962236104407167202310630577,4558194785521609919,8386453215155981085496098993965037461693352069630987349184,17363574950919752457236017538313589,2228553230127756578073585790333,696981373615926277933395747456360263331200,1399403277418689386916768560265882693152132,3356863892909794642025336221204360361243138920832111131153336407305623,301053965957243035391929761,2505848167870055866509004778914,2268163680327298889125682884005,4558058486882971046,152341183463883870201982375,637615538907906127412532994953083094264613913325907383,1165246466865090880279735339114348750745053,340166209585703666246248756016818000558486945867887735163196583047439533616629,309416224746308612555066905393492658154219211269051538826957660582595355422207]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 110437260682136721703243292409807044220829483917204254360038173160701094715557129704909332553466439152009205004180682528605579701023351514437021140388281180220332408589948597850098868285929321786497881203705650708957518735638817384528539113392176631589389074074037142734164119805900208237728787694947072322981347863495281806157329683206577364896598648918945675891768408857417241813489971789624047791637562054293584726682700137533880109272446331014950213804094712144910689062877042272178988695630830726255808139920517041458935738426457054588944469837881724094763869374749079462981981321877517025374637572860036750208780675214126610653717995522332895912203504282476752635992630265233914441827648750190919398454297639332900461328232375898557061645709183473425446477147861852563658852298985539912211499645301004285821398230550025564457015064685341007088119348589021840881932966776475880701738087764270051102862054816425345172629648330946719014274586255080128350761876882023045762357344695181464728737801499737944734938092334265328280523553625676962577919616665361556179426017403077324345082671117496152006390515825600413614016644198921748980495279946596260844843967248471185157444964296045864596499021800786648702142144478121350741964554866037566530364393087944620843097053334258341094067998718887584501639380107565950278049661571163056778641742781145648242841297803504647088431014027692481080383048476260258985570409812988406368320640820207343650586567437712999809204463944904048415292761479436295681081734752453092723527850769878704249411191405696250644052065904269936313395092806161032534918534281282666161070994307049514574990397205139504945491666537809988260120936752856611707325681056172623272676829254999032917001962182175786732793542208357737246077762436471548433131674887703359835996197756483411107838458513062549835071760570631812372736560024616613812234960998433490616677516459605892642495386943846961003499961332428705155662993008328763338259228242825029440432267362764415518362345324351075807860554459235474177842281899805151546124375926863482174013830192648191359719432348274092186741982435619999993172797796904239759181575343724288898313091466814557960858359776827228432723325947024107413783333745034528039266432742320604021002262343010374334342544976566687565387473258147457923223695732100185584796411202437454871966219295712155618338843614227331203097389594251058790170391466407960622940110812229470565252237645140966981765853108797651576560774710778315278622101101123150902872910327758005195967293772937557083671481915728414866615916430702311730189957177416918003266862771723473191822302605210650849734982220200576795177602429695619296806096942578178822670352043726675204236768663118830215720948924688360673419235862331016801774429259940741308284248169545752554841533208152089370779940010320305519001645807340232272323270830643212445858738648005072100618080840769932364285)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2109683176782341885957790903881,2416686261896018120990117998155,3387146615047827863366995226198,20528027072125617919374521007779425,19797454239742374013706670617570924,3477168184813301357,424454711586644,4732897037650101888054693582643945489042444373572912295795,15659842683015283733511592911744900,2535607095586705448666949627782,4269790724654968805,102284832743,234558322935453017459273704,2119532283036782560947034304506,309522350535433719813124092,305894982708748277760405502,20771693258128664213704917442801663]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 29294515177430140316543163901909993152830717214050598098751598339271127993521012374098738796637614579833460445498361759918080887467917539186858308038672781193284622527824999380880950297635826269553528275083006266169265018745572325892853042436988367602703660047491863626445679534943699236072356337335342059344883909357845005640709966519423537907628943752730313382688571162853407631028538703548418919317220116109086755695878610823544441973427431911582270737799144924060378362712068522556755758893819945616409041146752695641900870716950075195197932770440278344967996071280742206081987759332046232391696894217141600685262436209196149527147958870191189495888131153225696179964161950343846151520373820147614290250652120634104383248981092027554256765325647081799613114729131570404554610411651593214119392050345266884434343523580572887894969837185268778177067138507245249859823544998407044206756220122810736429458663528362974580560465332277204325345544067454132525984506612660147901937202876610334229973665267939468527296024586407174291507984740586603954379378850600609077943676502206627374861243477546917028655551188169332610065299142012871107903595860288832620991959857309385315192333688168405124570618267320192384168073801413988176353186887262546470227017835457278656855919923470104112555386860437595542754322913286673567549489260521383471141063575218517555994489344115593647729354755343512426379402019484980659275835544150598072476741669694754376966152190349482597890793445078642131453083354792775371014018616017354385259562280731653577323669408493354921386870310942531216454584384915554432795421744319589775613659762400719388179994499762564351445418928157891251085475330025482044782373509923515571083041457629324038694543785155329460420264051571786950986828319796864110314809231965428095080978024173215663918615834920784243489089245138138448000828506520086015953672731890957779036876057887528121720921460776492212084341963121139371605015423963863952174751247027549693151731356716916287767410415455942513353780803234949784392126326084453742195964054201822740774598249582523931921327687204906875547203332340569599788834331133408625705253939154573362943074408288114005622836507496391902955896620172573110235438550702347543533390626518013159333080976172126649767509779352729478507264275136800323283933299182797471388582615110653035235712424965898860075829749721438247439919048994817080615875926519522043719485406358835064859379525540291370858711256331721566341232340017426278000598126190146469512858459718547951904732067687394159869437558675804520511425464483863283521011464476088675714884759445266045229925313472204042934331823219278242547350941891706818906249702420315653093607450990907043911724053436845710880342870296556638977160446968667291962257287296220691206583135350661453556153709981459302053)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2535607087173909205774525968384,15659842683015284886450692121047047,3495195780149555264,30831491156825294421747207325495366,2505862680293238163808900165891,2612397857966010639,2535607094700829046680625000918,890612472099288,3723878398533872666537685201370,2505851798927681759650989617627,33798524838147258462684,222468326869541575621652960,3405119358683132388,178935780211530319733633515,3333066186584502764,305895277676502868505539059,2545510615753270442880409580023,2466275198946146596971813679613,2535523667750022226142681248255]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4288681981989568206680974634549881543678916770182236954917683109816679269034755461082322780426156583568315234065014526750809455638843859820728853779960300660853861988909400303970060590682016229171182468692801876574258804999310328536122673816491639195423310592077354075555600390536461325330252620296329660093447724791458724727772585649171493349366794151214067491978236131867510582413291332444781729485769333178683875102084317209821659599518336512956250301650227906012113527706396598372986892172889707111585900211726696389380990612107641206188606696245171412060477318347361293457515960701999433386202856772876221033269588905238311270965672787512507996807072637396281747238938112430671404018981574931079189757637816078780098061654995688586193786948465429212838611257216048744279033056990816057998725143628944830193144103913874982269671689451485359923802427586134698895156966311800709991366843771642058706297065393567668476316193958178238974148741393782096652480100215767336896805206748555011582879837495860798114951018575558215139652602751351108632523108608687242114964262355053722899873214240310409838558853182977809131124619645659568295643162987165388026518209757384303568392430206916782396282942481183756668592257233631136894083813725607889061049459226000475419460345124460142760122954370869589934972990406516393317998344699765631013624862320933982523295416463623597590442703579092704226390541864479695773298908102697467615434783329191300942112056226089152629471599277582647754343545961495416682947158879545619401797747389417242864190742085454806895878824429337506712832670857068783570322439944647147379347197122913261759884748297655926758953040429336962668840691073329097538919705150930667331820223298024412076868672420702062544930655691160201108443310314938310349011162488895638896345213966702564147297811594796656293224426211936786850624495169502969455079030592770191632917132688675895781117472377452219988759549388242937244609666337039567283849091555330369502568554049110008893508566029491193671390681175814818549591234580593866261561001104595774653759487557269501190177008739214265035566016145309188494657826616904887237813887673399381104389749895676470694322007084144350524386823980020365321796429300733462832284530997861546706347260270625766633187487925709394806338329809123682112685022630301036493951182747503545549346256916126406439676797260642585555828990572219940837961895900357746805928091109915090687001727897576381634311649068265552168618899049133065885278230488119699198476814217269109360821083099782123211162152249987541354785617595537357529548235465355852968251938268295731964572270988999230574642094669395400246097924849547486383694303106722468300916012541351895066309607801041188948395899282198563174916765305867079502105771691073044110715846103921325856353986313218812873176793925428094265754806321093087341254387558189706382559671765283159376)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [37783417958417406112257,168163001309474873207848530172693590535,309521759861312199807742472,2545510613244387095289786315286,4090301396164705704361229627928,301058984030176391545893402,301058984030176400136876571,1911606726310340855394103800354,20527908153709925490250027991478825,309518217798195482165293617,3060269989382216441923482333748,1377609918271066835673848308998547958018623,757357465608142285075787988291831178937322371480433216,769333376871706564272244557015142297885996624462099011,340889143095897,1176149463152182360519059856172660199436899,82955121260,146896976177591940559759203171979375214,301053965956981317797851763,17282643397425625560111801053885049,3116838429963760250,146232361734076130723702281670114030207,2416720116099044340851054097024,2416720116099044351846170374785,301053966029338005845193347,1881896165367383631409548014212,1881896163891229703952548639366,8609122227330218094959199050125631309932278410,1355818551831445554656379490846547164443480,22717259502746495952166607808377690,9318333239086636194030309312527910500538147759514021933921,2810415495759704949,500504144766534733341012855,504130922225378620865131384,2545510615753198385286367032187,745373516888236159583578496298997866558479822605169566,3050504298417934283138130391967,112910814682926818980105691183646163123843235394474,11463938858573968431397264530635180389173965746,82955776947,990979354837798185186373858031381460038583,6302367037557423221729106554138370360906651620654991979473,301053965956963724537148372,309521760131528175302456277,112547045411868305535229422620549284397600706540513,4165721533499201307443945516519652993489502267100574394148672755643391]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5843797445348739136406439234310850275037997863693829826175124246902598854026309397030258339667708550385682285527851669388754504919973845125383085569979093208626688741583244427421339442491900856732939602994739472447211828572303663858953748218185144771818586681161358560294372652710783195346249835185125831433602919291061500616522220640785033692182868710595405713932065609231671294232680197935117646861475827173470581931866560131366782705308945585766262581006564042393626840927023827674592678680315702353147887883879701562606202358596819448027890104554076192739288873174113954528898608285905581425918481407266193501949928432206005381470663173834371827852692305238803178737569767761176164969347583664920969331627709966882413258347689840751063684538591093880410400926275370479330739778017385448773438441605435700167064393301754502595592962057828111804279232893104251347490455155169956335285942606754469518026393535562216463108668156074064779433558292067187500196139709710593976109609321693962516877803566081468861472722033118251685625158557682092819423018083961280616034498154515402954257721020436187295965263487430428927450167961064138479004130808598374434565373028040724504793963367330254661734631725096785936536130325841863218478149436777121944982779038541996625605987613595048314727059920256600870495560384072331929595881592752872133477445842823208613439881058920422239586507786375448946299168803404545158389197589412048724799722811873487414997468638217527376909110347313090186379328231229082564401595332238764676541727725833673430920652453371226430403691400270859763461353977649939670877308121335928287362751726314308950680641965973247829496235763321037149835800865211095714792230769605443178712256528348650062795557538382215442108707601999284024435485509246794523464493992550897317996570381464254858748913360561152675510600798608499259305453327622189153381405226291651789703068981543828430059808265148477518237776340502684408791262432297345958424560945647319303133031826564108511406220039322261722541844534033806394789120869006170579067524427339080648802577885983670424367548621047706486886992913539811330771166632075591525398178781883684937690968790312332349469121653804500874387132983003869244669334152306718280048098676410371996426863492395543968599187146016186141254125138691520126591680469125998517503690081740517368681975081931800286871936899156534083687614643096084447213532439719351574956149722650105390763592286586227385658467233261475413330264116946117963664469379052761274367936577821712774942734846778970123563437857465318086572109445220110150913951590570367962767518258805225389127360848549048693329992026395549010968082300341907887581185621701296032284870118791762919517952021662264011721882818048632634972336260102911848291908075855152034686701920906910947752154970905683598662853753181607541185880864677116631949748327051164340213784369960841750748945076454031822)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3060342538067312797524101575702,924955527319062584260145726237362654409776097673884715,165506249208667963667575600994064708774,350532848779771011915108618378191561622700096423955963547211707583,302259202013680962824385728,310730537962852451743610050,2416724951802250647213297513669,192707472114609405208976098993042520114439734972618353416832799092466862175441,1808401973002084822880881323499793267213340445627214402077586061007922004999976159,2179001774795802811204803114211,18256278320419099203068336609572068,18256278286563420004798862659564778,422937460886061742766829222488385067409424342126039246532344198504,17525992698588926757256427866862956,9318626605574550857948623714416632442265049515816837887344,730408836783527934841452073898155281109825565023286667,261151591625702691852006797,1035677429593853052940536809036984015412442313158899093,116066324010511269089523095,303476392731346522188428696,769331548433591395217148484234517753073256635086058958,6349170232856569625747268834515974349490940003826231096334864736591902234634834416910075581839008850260440574,538817877652991]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9050989877598935460889892777477111725995978582858532358017143156178283001916503447633257079852443831758257301040806116255976201175403972310041686904905322683575960641713169168877938104649951025876301719782492900797638999618413497261799484079697629678818400289416638044862988309458199542445628820547323626763802328997089620805947942935046970794526757332485999205275624811003302400847077908123947628199005532135746066464824465307408436289672058692406873253912282575489567389349563743946662270760956044231485074422588697744577584661980291922951363725691548475182685781178412849630156467864582381993575029792591585065791319294913685266659646589948972841470042325374662637578931575348185469055205162152670300207433532646906325527730241513034908069499727152063092318882085939469450880207996518273963032155445979923644233474399162427243832805180695930202752113327362454081646662095522293752798878710448039777718464945572238767252277879938452225460909646392668347405697475326380699841584918104082584580378052391650601433878691321787482523612086994899830142610324308274922499926157144175053991529037128890779976054443573376531612340952262053774156613926919049460032973262348862760091148214638510707589339230786673255147901758954264152406029857115868736794983800913512890521139232417231102323396346936431222660457678153556606317416228114239059895646622360397119407444309191819259721092612270885942050554834547448092940649138994201734698021031481854200162590686967675161906693426612967168614790233248772508455835691682703007984422822499448028281197211909616908890476903492668748396218913640712021508011333323253453261756182208258354643828877658027520198521099297256823872443800126581752865181418720491090379345371336072017866098480905274224888124955439242596627303553135056750456232796421415224168464852854900872612382774781808404698040970049299635329366260759395573985273573691435914365064255996399562184441399382358305274198501750418005106617793255428841541233594346162435053487299261802591487252103626030637848983778840649174529989597644343945344838009408073919144347034008250386137387798012913482606836906602665358399623206824405852250976475936373338364461688786750879823924920772544508133381888954018870614260201939198940269109099533115915043875004876115481531340088851989474484965151487557464398910113410916668243747257734082408203004305734587271076999532264432028413542132727950856553527081359654819172501542852202237750639403242646266244681165770332936531356881819068934474284715815892749749233601294514051855855206147630590213437804340285676077691469527781578468674620116440973023951735734797167669335660921739526399039582210973231461653213095777436497282413813290197861763921219107249162137805116652761236826796998604935957154456820765362572659489194077002653123154576810507593163331921364489812487205104379573312212820)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93912542533397387111032507904779368337903420880443,51427240762785345878256861092306115524950416698985512702228077,170161711675714287948406943591557379699,4558164018255509114,3451289535065117855243267774427469159138118688162170712817224068019903,23523861342115405909289860743051820241453903194395498264507368509226006213,6277739348001202634748927517496003263117168829784522372815,3723874771756413842449961334480,138858088342758986582152906858611700887503710861010,696981374021673534228515086570532227528407,20771693319788603921018606035023577,1393946130908349618513904672098341286983387,265991427100954293017425658,111946151675,2535607095586705433273790543649,51428221688644854057409135244856079333911991557226746349795276,5223346481578089647205890826140621854235772641515271272401,4732816209665462050207455418330994862382547649465155762161,1393942805647602359794887476251837022484470,7576945329111337576194802858206061884435157724143127017471]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1416148366557003437107952491068087068075157032260828755512545005525198604205387637121988242326227522888059084385563043885494800093213883293281769940145599232411986114905125350419993275511272559822054257804247952500200793266297744704584377963507695703943855513013300615387548211474860071364001834071767773605794077682805061783717351670178404274589150341356966058578587797931012526057530557189102132840139464592767088860616222666556337413808494202627222362662021153639277925952903527118851189043712240026523692049768824579533453227704801792490514611297122123576397408670987987290152956929782176972374959996219431676998004475575476680864813967845341594516234630649853007366339091623095448138996170054139541149301042640922466121324768629842760504647005592953211918133390854155718843719098219574238788052655034612450299075015764426028288071858467534017580343056072214896585475122757143964334927166500303695416079352326087172126083752166467358757666630752841672414598076586585335590640622609509987829884823278158460442505803354339588725494224240927090965594190150117539880106267771352700740609078026804712542336319679187811266152531577151200583702906448520950737832850006032321550034328930618378202086663254057655386478876521851164337602844152152523462287054237999816682456927551943323978030328532566379177990687310277783308888494802413747827792111134047665842695976399084916897510093752812029928813063534047185357828198818831050566484281119034915195812310530712910565247048162022527910878629407051233501196089044850962425539126148561871908162706274201310659072800735951919597091247626624180319371524628987604965008218516532310182494733705763830039664985004629551102931640573721216684261670210228896114335898946355513607582848530887960448986736209138398948380907835186932949655088311580085293250661162027059766982290926085662010122414707551718118044097661354203202656719948504569143392628818169330029490553720353771385071487890315810503924100026132482629785219978481554218099926867428068179660901032112463588406828668236281035545559502345064648706442415613392539184296670669193378399070483197930641411966283227186256945877765766926975613422860098082394428350318114129185069046467873914203515689628048006635890819289301465249326619023899653687172667441688987455999838505256207007013522898539422582131464785055648226772248903875703612195311427132220053986515016990581582310898345521642111764619688845156347860557576509093098498790764813320457706931370300597453774529207658064946281711658479202586851356222103768188181240970791026314315427607084901410057572599612653914518730182089237768860413947488621134746712317974847963086907429078737596166834986786622472164704501619652245104533557824136370678680309144516845050937380486113074876294010696425431282654547858361738853927986714169819813023820604824321806068714315613294614521)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2535573240645683371664068327461,17363733445937491051621989161810246,28559791844126886901709087133153607,204721882053690035335603415049176758606,2535534550296548689711916792144,168163001349093792382283032612989483348,1677081661029380816103560332201644444498273,3026685059595024738,2545510615753198385280196950374,2535602256783094851314905823594,2535602256783455148082531023213,2505885652244885974810579351920,2179000563803713666540049414513,2179000563803659614548427946354,11285505689683140621148284205481116773021563252,2416720116098017363989254551928,156867402922258055034950955904664746363,28558900489821163078012919912348028,2608860936255326215595259141899446747013667059696300218116056706390852024351865235,276875449492551963615869333,168167545014920770737949398177560050075,2109634814434805080021710289313,1677053079382236318517753881732677878036898,11642388400221708576404031388903939546827471277,3763492480381300652296139323823,34125698701455914819976092592458124420901213382953328815578007429663865308,276875447114721739847121374,28383337841885864710092748040462915914677047626382082370270520945892571621,1137488196051196530505823400855428956683139291938208237,9318303302051401977919656035757093003623681226028001442290,52913986108131990364418310604615931485437637383036769654483282889584327294773437128680936149861886524675395435007]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2974511389361357759348643054113726054208248784194736593244932082949935459334663740031325227944155713396451558489815635786248838207184866105479709916136536095412797981192736911332611320621310060982840475186040109116527708347965583307397908415406145455718088313224887161420904991177319176784679821339424240026928610598787356097435248864908877781819821281095833443316993505822960320326145521052221967839648799644715724409110406754756109549867436253821795471140080855948282522404458528624858717031517609480317811083689272311556920676064812796738705576931361799287377865126936112356250914123679775032039301581556009843251877981489648983661193383006157245709455398251640834183659100908067848543504170100536765884793512887907909569711174391250347921585220035191833590080743714759362188778023474863985425020027114444199768495520973049079685369416635223183887225282609253091201574582686378521789157978085881360986042819438877531981244813168849950645434543238918685878161403549716711227448172988768551573924299193181983800863824790221837888045874890659370773827654426804446752298966768492866544729814981817907017722052561882256779145089679435926488832857677109863600450564864614594332914579262021636460128060641972691561230794774386832352907148521747725091275379372219482373843611649836587274179010298081040428767883650985141709671783176803440556659691605818689630171344531223699680988959643213475235270989880539809731265584320445185424434062840021423184048114749681673405910287064458666512488664426728934864849137253765982876323351521571492733930061356291768768175267483598769225551288779354214766229574912633349980813832087707631800757755259468746405857835446391546405968622862501249113537702026679310890302954713624734336862968816166021460840723557129717149739219842424037975899878357316126865206933126435167993596623036313365999203414499182138235270297304315240305916809180065378844641703251047520732376369684840575703472765768249179077325732305930654038798419540224754531483707467693384148820565094688786041516514070846464811027392455501450015871841578466504904229435810595784840903237939545785007802269294475197935880955096704487691331177524023888180615263935556303073316995488876245230272158465787802169522488746385406936763325402398347150047763187111130725577200078909124340485918275526957914964121858089378575355611668172329215995350364056840326116471328368546024140687866359617307850948823971484535870680082932654588155086772000314980925318836986787361854525350393663473011427706223616100857343377754304844422546676189831934557983815024528223420691437814243718353064490340474442447334103574584502740152414260073254732075340210273311030066742110325808921762533378034400362837985631680542301780059820831845901720000474908311327620708982711550259886470403157086116567312655234674484501352349231475697301023160381117613996)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [301056327410700445172415079,89161234958929411478623160616516516931571181828713,301056327410700413224368748,455773889440793453876886125,696978715322273208257674721511239638989422,17525982839799900907755025402116809,28558900489821015504082321543576268,16949894965458189108570498747105282581143108318,112912465422681459116177151197238652614922404018922,28072063238211637343650178900245233,1399383334779248704300493033115502464121743,105505995664,62074259806616788314328261195079830094643995279209772245072810,62073965468694427689597270105793699700052843804852457556163504,11419359166853371319740980586575646925468646326,30831451533064366537253354848795581,20771693319790522436489460708424639,20771693325835151534562593695480772,3248636373645349568791164763078,2416735833167969238133473164232,19797899945311117383962035313621964,6277739333020587697636586681446688556871387561352212167653,28272640305819310880390265354339329070347322087193157924162891873788279797,5615722234840921976854819951051926372562106767897032801273,92450550312342547463111089430959767088855360551935]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 7772707437926446169555289807874411255461492244055050702120541914197518409078069870939270356884314054855763431021262355644091775432066403320282629072718866450767260043518604508077297846200941408555636961595118912426119475619544129981290111220209161733762295669223717146287928223918629124954327346633189125053711271104167528060190207855166288473055793653973707375233358590945397366246990537170250564709737203367595921188448952412992994133969581085994416881625111767815002897787401091948259658575031861757215145871821071092384397553746867319282895042937078318999953434438545842359744160072911116247788151077414573746384620898362213682321971281245776548584604864880444297036427841839123203346178848151284740600873203830559349693358564809997370246766571401881027416317247969122472934430809290336497262015391528696817445504217679729046775320961392094139718754579375967720601113184059142018768519462851610074898551248635404176756586154968882639713413784267121764277233355095185480017400150453141974761101321173349673143214522588803419484265056786303535370357676345657844906282578241843932290941781377965081536988237221345290273419324365891420387448203244553870132287188484679609919971686599499592976193548609902804797138992441133244632482334756856398882413915943751236289925491054151269254230188421670838080863116379922537425517462254064766905615248387946364835524647861161213605074513744556188163121201360230846000950264462259188967933141368086163421322396968688930221959163609520652972780324778207620845418358914710451172626055488303645499225053659730354872124943036634278778007237835277518717660965207657760841435965966504383607761487071441583355704120568902475229239576720926861198573781331370973025547160593570319111310203522189278496025349317828190005600191519154108315189623087282573588294956296371863991310750868781873380228787935785890663373212834588647706595327531635233427947226610624421393907335927785683979108199785595878501825977818781380743566046340720268872658854431596106886070411127591058181095285331509584895973825828458847025735454805979754032990810993212735030369211725148386803756453535560775459340860549030215205565754492488259127187659324508961757726007915002231111412910578925277934550769236656314026973224489210028672107788976007624196552203899821456458790033570374838177881265837478429763224207893547402891222539415576793779918179863287200746343827202324070413293160811256138287953463904903275774676560276177202625327480366345998700814330186938739706518040003705480869212795541592190083201328317294484562383727364292331613761348597115992276393893142530077102284447047423312746828742566872141805217626690203212026156333678553841444474292947671405311081303542720149770534359117658548783888346192223543593405180353563921582392416689414858300553804304768217003664282913192993440798636)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [142242000349742539096647356071578615065,51026389052968526683567501256844864819137556940950006020848938,4159633292952730481634523888939,3060451341833854015114382818607,21176103427941877488449792579878198,4119990192014934616617689300279,102285491512,3773395996563116707419160853817,9724235673285715716816395162373579181653900606,318466015910671610007381050735090809713057085197613034869825382476466751094082,295010370147117757171416387,24990394841607100896449918491311429,15659842612881648136925821688134985,1677057070311498403188275504504063138610512,302264220284761710151941457,28558900489821163132080308454702418,19797899945311561276755707459190103,13738614879458808304814527938214036781098745190,146230333760530158627960756878281981292,2965911752729337720746615934222134705954505869498600988151305512074624,4152236619634191999657704109110492464948989666742913470763532076858770,7577316526049342186625734724458416269760192118114489089441,696981374102783342633197795423546388790691,696981373615817339214514435456319727091109,279553637173492558126275014717976756519862003222924134141236306909490302860717,3477198975971048878,307102580146509050560101807,568963250836354785088118701909262972057460643325376184639653755503941433813472517154989745278194624413183]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1031300097015256901299100692354499094747486504400907561347792231716730767978253639311313579987451031917028426861213726582778978990486651930898471354189149527418795830323792119275615012002124814763286588210352919868122974976040852777341178163481066741728849477411868600965466458958387102171124819181864327906364816505515682516736771393491824139302621830737702824986779602495603879485280502991308521151156920738741006290946599402279672700700064256927859814709172077496613041204730398551500542438551476101266510217758428899770974281948007280769095727958454807510936333595115193809039160581416745468435410881628383702114613868911972391083785052511989311611523480892948501207649301060613298426496295213398017887367136284168026271512720003272178242733382089242501919713943642557013702963396580061404556816527300446179831775996539773784052778684841063269551720015428621649571560683332211063559623506076044409990678100972068035765742232734851863057042482073623644708379494060973670640407650222516604740699155357872607326975004393078050270915487222333926021174047946634305870140186304885987323082645304285308193380579220116558781392841618686725494767324241995174087106092292791599436003796288054031195289918236853566502574692164634393901248556059969841604270638631936902534795706584026613382105210934156371465586262105908999564560409966944763415287448596013544214985046556339180910621600801918687779689926510731784147750218035320117913445276029164598767526570914529612527672827329387839646676978923411757903991888490921355729442463823416054625074984163511933127734918686154778251128785815389910066866846989598688638793545363389145059092491366806967155078293726085514902677960292807281512708468440103439387768057938878634608529197476965525773274641894568710767105064610048271050132922181722176890234803974632242237173502141134783824938645829910134996188117364863565225063170971913344302627392306100998554516161213105429754138695287907490066441955872662938290773156078954858702208929701152295463205538585733708920889911479747887512554296781530447479534478324910871187826935020747853946909516408813887156219126209311112202911108820811994556563242410527050854873576508761581795219393069206543754145038427397051592952046471539940215712085000499522420690762457057142267935369734055947829028996988570590120892962078284904966630067223157960448709332536035942264710484105590815683971584000425672881014302645735926535530434976441993648743000782758429331238175618186735178826731839798722025754664329431466304775666561660022574825381622816452559768444388293370611432388904643712604535126493002232969040102095825290008721617596197029698309137210509901832248429553004212218937419808588457833200191594765170444371559006658335393098797632930278426604296666774028707719750820867780096644497208423618446480697403954489331962606433939668735149)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1399406599027899617105753951763464609513315,37340047522920622636901,4110115690790947402689037483879,27941235156472830500980549092089352193826019378639010683948913915754364891,85080409377229439161536486642496978909,92816639476204678200947785370408898938192595828717,50825399197795074765364027078082801781043485516652959676907512,2505867515996408513938403770365,94769102846,3496090173765515949300024950783]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 50736996848472953889249119354471636919311540216761481848611001258129638606156749238286898488810507120711351356548054801924639820270621519338078676812170267512578148520915989569972585240523984242883750807290647570761690692411542741345237993411263297196558686751771196661593574197234243359723652484204230152729872846064715746784497167636353100424170439671137889493815977250028601762633240558775257432665166821923693925180092496286584253657910603625987115374439898350309720056430798988973654277619395135637463863449282322169338047270995956475249911121296084801171242076742792945309757142576276079170534417330251856491176132159207939846095473933266326824627484895672860407398118766645157871257459500506545377252017819667074771743791675922902241569722972344597564449949219239831601889753622150762626746309828105662928327844193212816890628689329037995738838409587614499395798994478778321148038529853653008401709075916696954271342275142659873793422139593981076308166356811818656062933037656686079635721368779609035280045255488344762181448981638615235087045336485335660366925783115485913835195427535030881373586798816524728032911956764730328926075847087890940822937088165394485285010415279435850548433509876198241985410152306881243238494765662921986486227788177686865044179864586997762341485043078090056192667506061808132864667417253477181648113513569880903227487403316924782382178762987097531552615265462683096171953868870931153749037310421261224476925376469698112906826986912409253260504486138283498447878965042356601853565611908404503519986218081617234778449943544333983238401094080150252170669101610827528250950725105748481533804062122314522545392137722153065605523222307244703567055138419739572697919884948733761933593432458320292652635243657059973835295487030663050532701263133445982571205727750791431750029164888787301583165188732870199880600592859736399299059672721311755015479470782385932694037614556875745671620254806598481493087639104028705307560734178324569485280059595374465204078143401913821350582987044240541285821006616499321044748623161675073624076232077676314424213044981781935058080683173875972881325539583291442829733670272372187271101058859158860545382844971747243031140943293505450826596106735085497919521483026215795238267791861240914483525897923703840768127984797668592307272190025120239436819125028489233347451021752588501843805240416460100315012146329398359041226005715411801938608849501725724153346065516289631928292851940814655348392533554491081973990655789848520125697997237107588316300724532627065212375639637291005755952569522791882396939724541052564819460508363058155292030902945317552297381254776597953501547360160393158896712021214131543812683582661924953499219276390551605834830790162853066944438315522376765100991916482516649250813)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [17850105199451248857780956182233101,3774820394316799183856118753032375319800869146957930751974103654252563,146230739408735533239802156070822625304,24297018692634947130645086455710775256107554794795241226712610708144701507,3773388742565441130877428777029,9813378803598082465247385773920102653076848720,297423793991231607647453265,2436495719490221147380610941011,3087275947180817259215034224459624870527010752453214144546826674913397,114095997061,3773371817308602417317432148102,2416730997464582655828363460743,85080409585204574687299987454724554888,363699295522747541265299274331414303700450578003946597913622397097,1203380024952610533173281738758475520819374,23523753428276009981917768077220474910806158368425816790888591111145832645,3765460127175426246,376863333379156682282983128480301520094835141900480275925327593687,11463955215391910327801390824270022596834640091,11463955215390611946575209965689235706370375905,85080734083956028188793187924586414308,383169562540061673562032395694493981234139410751963376,1904776276840063804583755424203517927874450917556754543450922770458992380444066182,11463960637308036603391998029253540878900969982,92816639476204678200947785370408898929392741073407]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 26287319473230036991204185283869975848778146983778929924072936667811519127231526952234398512579571838915035183932927257753391407187512731710513691086842315197346068555682595631713177576372351507879152816060511928014980682457692222983858301032273519320581070947130402812163742677211422497494456308458709566070525269425345835719663013500413877458615520537702177885503140419387400091002610345152519796717678409013093526235673810311360580420029237162197980775006960735396143411230257465138986467426467696037074937708571899349821180440946307981959438386397763674407246038477743158599161516087783164008883986003115766716305714076488320613783562544729898207556608094869403209217160235818910335654122105930414961815411457359565319496761807630258896733313654134774578525340153322225395394337493375030416092376568418323415517901379377465376243627862968851201706897943957737524066752247430082145987085221933744854707706094966778406603894940204195934029592726813291539664691847480946580268288127581194469868093335660902023302388738729770903575621039546381142038874931986425641410852833858719715478924766414022052404336038518974511935676218835284597200951612724928329668540242622611382380510656544047597015199826579586666307295471353547632256613357466293314818831018905612945548328106735277972289589253444933386104564021119761347093633026267528564444721370829323984766811687322994810134836346113070344938743326613859233950046142652104212148565553516006741905369557275314853248373857474121678622995162166717701229813831008349822330572725470345027822011424970349377257561250752449012913780214042637108447563477416833508203603752598802811047832013635351529237674216415320800496443233902040700285030048621680632205675291830551201616279897959125406271376762601533565856033954096886915359046467614151946606038511735095143201715941834049126285904712271979594623973248077401290835761567590990651641481700801773804839648557073958646835890201784540365449352744907852425409385350414779365391793012407252303526709585186581504087280876241865172990430693584953693224097323970115905372752490289809868638683648143262022223345231567769973053473475391072353043446253113160930248022373857919019326763657534339943652730990747918654810049753408677224486914344808522874045703303561222518770130242329103205103787590328669491479771604578171761616735076067707657066759867124064276837943749815960529569649567037585809861483899538966479454195172089714701379276327051244676527385990052833979882164362888932870209643025990503263692978483016636609972438416351470487860860573496106203080940938816483337303574150592658166308890581065083036396442759110111933053684535967184948186015547843779228849266032672988128642232299068365629460062441493826987768962802647284137294777594152307570986072920372374622214087099684319970877259518)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [170823160983795007849181232274845385270,2535602259293131164398385939000,2505894116644643175415385571926,309521759915348796117926495,168164704992225176103373618154284696342,2535602251470360480673655309079,2535602251470702804852938916632,115168035609,51428123537087200290068531468494162727655842839633235082920744,2535602255455649906721802568492,22717170371062191611217722778862382,51428123608922930552407256345872382100308853622173753858605893,1393962083591182548262054598700551268778846,1677039790022628533589736345282009530286947,421299188015878226883853739275891143153967961752070847187506086851,51428123608936080008037362515079484425303087286995150883275725,7552904353548732234156410300505515246455525616140329567191,490423798219736,170159033892521122454639489427764036577,295010370201160965587354594,18824344284335838068400466421761001,285340734711818995817923562,2871484461052087579691389821509963579208036830701394630730497256506366,156867727846904409283745744924923544575]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 8041830933006366937463333337101071619666247307826984792162220152680986979840965910899055565570485740816789237527766754985613827816161066315897683654131053227123836038537884324918640127683395042600316530552884725077691080173309490353843748913617232624041007429454076574134965853229569729816842588760885368803280658735165301324405029783753899446556950043297423316452461154461647051696329533916952623717118744319218308636868383296644015748952921704604825771898111773826362227200097420800545075933075385501079210781696771036724804760431807818817629108488481204160670874738372629378247390876752005334731984881916050946879831322588047095531782138453699078229395759077498336402851680123320011366655597700706155976230252226680399966337056406493324331631904850791783053879081089245704575457379235616125374500701754196742133568995402052594664463501150316859258559594708344894847777370249070355253177590043938876907764993100044363890400174052781049116608627873489768831465886933095123183352300181080396077216128955828826330915644438592980935514923320076887146923708052920106985339247722591544149140855388132987032860741697311436082678181476651399305614117194917617892416584123003999343600208509835599696332591503732241075679974496219664585753390972447115214601393559228037879250900199289046176797032464023362521507311746418464588544993430809700300539527594220511593623028188440301024032490021336776151677350074525877547240011897725931807253846617869888880530101060821035963545674756684065899659443593654934546320425312080841861950761851939479772495670289547449217116987457994462268943815466198771890992561848195555380009683886856140137370513163179816387244861287072674095030071745012370744863728561312775292398324354920063428079080112088009005252353225245008706540505124941430715295972340269356150264280538399528208172200176862610838852254715042184728888976853898615098620204743551391658860107269366647167934370270672862729481833479044647921199334810242701278092642972045857667861791226268739116669868962346008708792584866063908007246803811657442214593017216169211576484290550596804261150606007396487069517699025851903363641997050201319760834441360604571209539450822967256982489053243266014813134437313585549933495258374922365597888935620480664492142992148678401552065243742008916112592706429706720270882728837634415351773103790115713484231969271502588506756916768882438870832820674908399424890316886565561253685853285572280354901079525068099560233602305937540137680124058276456572281331727668119933460882105815923409577362479492363402071346439706133515700636176717768468201814349364799677947976057533194416683623305471081299459007871734368635961350441189713392988696290401161707969220033954508584929583719183654526665486304895891429881731835508152569230290621535581360077992382650204082159408905202834878602860604038909)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [146232443061774064200460801659659011386,44396886660490546916113424542714428933246933860798559561106789,25069929885085785380395603928040806,389269533541735,92084159848,1897344774197822842555540442151038454735264347385393595903056729135864489365915023,3050432971794649084212493829520,137389361541685411902245111840494798289462650226066,685486657031521229549736402416124358339596715943413151,46002230849522467966727108995036351065506533282658002829329835,475121129809183428032677293,13737956023668885528691216160512883036594521519,1430420405169472504040411448428227052800055949127883662074625517797154908036023767,38633452650191790438968573308510452651462195028653469075326002285463182641238977353098994948778147544297743205858,37340732122836782859749,2783029452564056233216267929062,6277847120231455492940662973730183701877134239637891728880,2466253427802507684778611099124,232516304018752998322971920521687842414083917721095309668848987689546076800511]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 519127753320997321279507309393613421828973253717206690076130477933489153270340405549315469421245799088144025677271809550353240391259953400859270050932769027938626557827796490454422974892117644396277119366730317333376467834670901279784050959361009096668670236713460662009112238955271091131274994572771354889939489500811988083373317208097857765300530064428245755864051865910224101986876585720520602615577167434306244374063830115650541200546054801981625574609208461212094870719605176384401540102965069660400693995662208359833996891736133636496755543986965620963387500677922538869667827402952506267899962009904045674970725114399626373088620871467954317263826596421231121898607026777115796468690564096262022875765041954588182521594739867987227449283648281208202106691935747651473165872881975828700289728495915790356654040130967957837426850499979731289156228609209173884878244279385057437821395118365359414350164224408608855670568248608305469594300055743409184589617616305275304803243672374998390298104587012943896515300401859095152844650670644354851098883960839858344574884160446280920113243960865417819677167994840813383740059451047182941524597834741386220579154110893793294254499445138450524320100521191696299367669917949486360107756508277279781932466118223275000616438684399245672303913359813653890211129678428992280829235669491929700662156999432477619846460925188800374325295148785905335937473092574413880902862758685751443781424568360788530088510742927189757207112236661116376451144135074452270434065076480068737158830177755884493858989701800914834683160128716551476816772725294421800364979459135065043712963162924018230201815958085925245415972425504484452055399087968532885205255819331030798945074116404195280928898818033736830550515965372779047792936304058410651218845727836005825134104547358037891634582444291372536423163472134522341415682097382686882102855627115147797979651323134794642045226232941591483946507619176113468469748012973338293644206566534818837541729507234689213605861432754880905533078812453602982902023330403968935212957617749551049345823006843814949808651962611484325098011939581119678914235146128663340403246936331240959245480474274043824710004976707934502040292745207557596966742530562687724915878278399232055770093214770284879874480181031794007340986269147850866095706661304236379195306969963702641635034151360164528139263586664630255630342468370731458925186260172236836923221312997060115846963532831391449510750500607574457243208163568206065591282675228912359804935515419858738970616747321683798234136564718806413475374026011916629475553837371593123894444326326397534875591934168389639196512965799568117096417149708583969765186293472270943845732913769655535818578439748702112560138826186598677694247730269431784959846073474638717649737944519016692)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [225277089464600328326180195800592826726884069375260635051212244434006430729771,83492652588,2179007817358793483903025432117,1911600679023866543206865192502,50021562328828112670415814364207657590811339105259856364586584,3087275947180988853822666123851136159217413645687240283522079287068514,84566525795,664292329748109851069134633869796220225381,696981374021673505213704561492348910585704,3496097431305398786334775854954,20203548138593077422809114886686578,421293563561023937733297460786446119955003535531631817219717121976,15543196621292995993514146404065097186966430541297773541317148878584167584751235024886,231611678321568362786162525404611060256958050456456699159645275369443950872575]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3554363270259338863540349234714780936998728548407387501010127055881870498443264010803744559731693310273224112026774276546081872375276596471443332132177044017965928820885663285534624339402650244410874762313744967094487570450065082262100963714689159367396737658795150493682631133679349097505222247406282732025419763012933245342181334372543544769352283659765223997808036674346563866024111713622763487598978874086606449652313078842616684720906927608351562950290441513585622347409124321468786519877919977658132074055090924373452164334099045545217226782616837545616549524393512959124179374496606108902061554062922236747404758263743319245326076056130583721139300808319969816982533720930094458966853799311522672491722387702746101333380626951712645017694095342824893635462886018739486562720757803030977811214649962098859935082465612418081165428474114246301380342982881992640193237339264644530037829706175438618049787896148990600509429802692064874664349830748273113776096551097082402144452754371905315393700312101160414265605118303227042582466556470627306986663318916156953321745926058418700784054914498037271775998600138368483301176559139036782337341475446467186690067926251520066300853407335868892842536878573676669823857516188046374533268191221256927947393776188316678849440702043369455299945027437901384807190588702969048689607376069929330453146298998721761094742988378280578145996975651775331772377619972018795403240463040301464632153231444889935790883381375377755331016629814403475231193502465701879143262092827449427153894341199278526529276688634190157565695052442771692492716427932167934953564659619185321698023776033514247216968778616842082529724038741100382535409623070637166598736208800274037514023073123901131495129950557222266610804450891957315841970416934442547486372123755550946185100881845321748941494557448413489236474442811187369450745677407677432770548968338853641192159680312941569973597406020819683294567429919117602240643585521541703743563911789007231234946045041923341456510981145313012638421468899045833572199976817939334749917786257787902092590559699226356838469416211995707899201143307837329050162508680771796438190752792035167257576462926392785812075631845271926437447766527503954075346577295731869866567501888943200034671716747740074807249552697645813300760520102761411762159166118602287595800701078555191437314194827697928356375356391043704352687451930205363953759008470330655953016737339411780163570634864520214276826073821409495287922968538047115126279965010942887698458088688479410037764787442959997583124632663837602813901455997821521538008993347147165052652945018115023727978497932048574741720107302109457319842635040893373235005661122999792500881322839584788726357722177204071829199803607437555028560062477421070144256108201762955360939909248207961156363949315795713156192108)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2119570975746848271731569903841,2228558065830782835010078132451,4125796476146305252,2416692306525116163346448140517,459410703171527897864095976,265992165349019642583468266,2109704937447094929489309878511,22717170371063667386787811066923249,1109322436390870646735111735539,92082587892,4017692511425808629,305895277550384486753126646,2505885644127687988262537414903,3333066190876330232,3405119383649798393,3723947308338698502104853235962,2416692306082340262381890455803,2228552016921553701824344246524,265996002488025729397836029,5983548095737220752137588580397634440198429584432358312208,272036794014727426845559061,2228535091960079097015898360087,2268139501367932499807410211096,4197862888555432217,295010370129103371549427994,3050424501787640197535750572316,696975387951878086046353748768245974452511,168828994590458215887882316837028481314,4558194842168150308,3774636088164677359493885845263746787352618864849763199300057187305769,162183666145628866205820840077418973484,20609364655448620215353684926875951,94768974129,3397062224620361103849825519922,11151712112845178500474728578559920680766884149,3436676305877493272646597495094,101211556159,2169124849521133493968584689984,309522645683343297752058177,112484993348,162180664002341997041261789205217200457,37488342121830962841931,4089589554484496717,128623429618037046451552907278695825465365865875795,3060294170850303987673142151508,4558058451985910105,2505892902405152137943028910430,114094819679,3060299007143878265346250656096,499231972641122,20284846164659649329336798832970088,3723878398533530322596187130219,3723878398533872686328894507372,302259497341747723753048429,3837530919917472110,1328619892557710502838219441234607992359280,4161763713665943921,20852793184773992594556024572430721,20284568798385837750768040214612356,3397013861535927422446241204613,2812787166336308824630218082694,6130544945000878321840239210999736754978771050703815854480,297428516934245611226220945,20609364694138969386035817801271700,20527908187563539067419836470938009,168167545183299967749014950237292612042,696979378232311013152090488682407900531147,1377604597708755089205620335930273860209117,4314007829620024615214067040592877295064601693271019236789789796518386,259950487946228248299063796,2139382857245168431125590854135,2047267004746198287998417860328835457337854,2505892906980809645262062373375]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 41441504549317850503747821343232630161071331554622943474215482290947139083854495686393689170683089655804393021315779155196636924880199844029472711022137457342952775036535900271225105070563753505118785184509142080394996839364413124422064063486490516228673574143814330174410738835652550138984987676246603841215517467657199749632570093603016610414242297611379953952376967079771301964119296167319819892495077161551994420928634201626130073205665182979125441399356345799372445929706241755824845350440541389593498397429571508510023849795996015757816229222533908259796837189579452851939994199546278313502944883323204838216868516316949271355805217951039938032179137624217450600346594468339959158952750079832452061080877196585306762685354008329577266538962593551411305783359273388390516416368317793701569998741844903089153797977834939118756860821720580197349349479385885834745601340242229010201708448964548402609706540040871835444300400234250805985651854007804212485068584086596313243486501241728896592454691851180251741825391306157349802842194575670794352123199922510650249461870226727775393842770934231682514498861933904570791204712766097918483956794657402846602199754600686815651807912369473247940190457612297129537287736069327072904474392275898528175787937250850684385184076212713537817854458000038399823873886317749097295452931677631936312787417827526701456904718106176093237972592338044042339397855304574420130354044463287586471529260316657548148644593998578491564444124451338827997748318488565095437368727633753585194977824599578360723740993494730611666530416731485754759059431556629184418647775284086859922426589449186892549140284022003406868197496052113588071493614305309115873956953212964192371557742368141750933981967507629935220790046473810079317421801640237483508601508561060365260838966251811989132077219800140614483880203027382623266385813782728358443601925806879784523671297924438653993831435530150812996055914917028794148215136597679348077749813209510113568626759143032069720855392362419415448660907252495900189439039775882980713161226275572317844746785903361715135472564871497527578779624237809912893729028398330810897644219304787212356797622856281257837969391231024377650234576247762716351959386337058829354419046795102166328558766918736048836282813158766049862142570356574178033897802428663278547715261749466061025230484456358017702640766244218092034857428770643026188698280485853836952518805275279174903428784439078603633785112369323789517806787716407862988379647314556114199183372321637026177964448315546549521414035126260275687222049752562053875734057403551590324746123392880138489206021247525646284663283380564260175691377259128389076094192549411027334806068951987795702177333871124723805187510443930571604140356191649478945054780339414574481677202683287565349984644051441010503107229217799159319429014878315089306199581089531562023161888435251695157854991052996156687180429090997093695922014628113421905347929137276263719228281187927835379403447239731133163847831843080816583569227306561118522761547773)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [701496472128042,14020660530683201473069,37340155633507913845296,115170396721,9817647000872500141910957034064439,85080409565408419114107496308547799609,295005647095979992025811514,11463933434661646927161647631644281466220333633,521214419454830,4630261235785157487,162185045478236145365597251973906320270,93158362024,5442024346025241401983044672629790824733658028,20527908171843813198888602462211003,37339326867781042424767,1377609918271819603565070660635191586212813,2416686261453152128236166695887,91352238431623889030959151645282086227697575316440,6130652709924024635491360417825425802138160151210058763241,1995200623311259357895280355597554405858131457454538569743970375191544,411425156286633468898449798888852896127885791737288108404647775231]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2939243046901708842632764613506283152137845878892526683000564490522730546240389101139292667934316201562601506936710679906443348894602674657362117257589843588015659878181843551227436236997084045276874270059187189703936388827142582457796797588089749582606678754060002562783202640833458900995363121934185595307139980838767523227651721947680822055753629513393715785492536091838321990719592114169571790603398589081002485926063654028094763290511293571350791168687011665225719739298859581982661801177786208618305838071713477112748601941273224489259292594502138968693481019838106683475472681559401672861945385480289216907341178273941993243389469426836131723059817724816663379963701778320755522309664063857179455200054273393332831061438861139986966262101641465285854434514900315164577872643588658840799277537673766232424301392913091081405034440013871367390246987822045034801767772737841457286061500013773708065998074046293628590879316140905388138420394199985215037629253127506371851065782228670922548511236097751095547365945030886733319289932696226418776375201707463357881680623845494368200180243517888038942223718643098913560857394630049536528502074621806694539973082294255697391066766343376836834322282559208346707046330385124159527440112506131700029230554769496909418469343601831212865489931876838131863493453423174531493064933892765630758251097726858731137940916095215237377301190566965645523285193595132661293851192586427962616565752802203104364295709079510299164410109115388709493137625110478578912110266241363276113311411385082965716451218374792302598234222562012060146393579698063557342110116320341593256050092013427750769810462080563713814335755191127609566012444385098379221939819902330890185214770116945199147678826658960583761885608326109497285826034665983710360326318728998964520173873660170893647158206315994427656724928301636257735184813451286530374243263828052084951052977672812180614857969778723121663682601549486138317515867352222730837729609481912056781754648212398183098027608084932233269910880209262310217623966798395722297125307722050686771003921823016586422402643490024236846764898474524899496466764387017587148447131950784128524382901592584259400910282284638031703717689479732102158734938022907800221942361037205325022968383317200186769990333020027978450202349494847946939831326546152984375040187154635142862892915728812095757406645921880641652496725750338805411480129339026985282934049366838581554740634322663614656616119055630856170335676504286339351985671496332049700259002889494490424476341923444124366988760112461169300686510811056391310973592001031815086724703986323676505508928256440624198450117563642415444196146727571101535661932479031338894916015822326779356260053745127439593885900756769279317439176536608984871218523993080126080382650496611122243793455471450045963834642327238640412627971817211235163027556049)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [112485387362,3333035376366013540,3333035373681593446,28558900489820572584035370503425132,3486193907448854429448966294637,168831915732862106970707444338844290161,302264220284761723036847218,6302382014662566931666794547769098085898051282936789552253,124972663165695978151328805160670423974511626734873,2505848162555934200264742292762,20609364655448620215342686585703707,86177991965,424454709595422,265995117350574763652304159,138858357155005623038059256952427912194374889098534,61872902044746051287830151463695172252950961656154487343697218,151124730489873892184476997,4269916078103481670,1677057732004740191917284984766885738466640,265996002487994943072259414,27747505070471805856702433655049559,3387121226720118195213126389080,3387305002041269466960492219741,20852783344124905237880554976759136,420056664558946,3441161375343201635,112485846372,3405066582124809574,3405066580513934696,309521760131525981647949162,22717170371064847978428319687921005,111411973486,86178123124,301058983975955051240115577,3773381483992360453135567834493,4486062474621898110,2466271564641623431916010229119,4485992093531000192,420055054044546,102284447107,2466271564641497293737410841988,4269916043475307910,2466271562870555819464691699084,2416735833167969220525984206221,4594091650541374863,2416693515450629498009875533200,27747505077724918034507050880028049,165507466192825623028254000201392082327,301056327464807420964687258,424454707367323,2783031875433786386051299495324,3495204576242584990,301056326185514614447820194,4522141853205548452,20690494356733272943512330990407078,261155133526665655663480231,3477198968454860200,19960307793080851865634168985767337,3426735308124878348801060883884,771865216306605,309521760167585559623290288,309521760167585565529918899,37045548197671538118069,33797930334414243974583,696981374102783342633197795423551758421432,50021562328841630623733822239996337889475550646414901330759110,301058984030176397720210891,295012141214655439283834316,4630261200081407437,295012140674186100604030414,3763492480381354750471275695567,310729504278554814617767381,2436492093598800619552056561110,459410703171492704633408985,2337464144453429568333857476058,20609394428881085282891576839917019,85080734133473633892297092431633599968,3441161349841505761,28189993903246584499683,11463623059252876713155032058281173115074137593,3763624253738522702411987832314,138852379722258582487555446372959355820630724201983]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 396000058437595836005700146476232718575983390291694230374423260739986260626425117753986569652274919493908982582806248037612651891133067570569576591529111677590706331449249196377752114153289145530664705321593026076802999756244143901156600775591962126742646328695359788277243013829201334129263081508816773131141053129352182936153610036180605554564759333139194682441916269972035117636036365512970706435515223310227348709296303305178954424808775327402697089547680501259798768124720054825620486855332341364877062311083170118057150651656220965521683588815511152984230710105577094834791264351111707492886439092782987551442883334229109238013358269710228415338745846238628073517462861120226510041969394024877781499876483912745038510205488345198372385622978364938670377718381153669402664327303179408295925391544962885279508912538623051853940837336316786268204054211582125049350158882004382699408513207016118763753277831134624623710181854891148807543954526102081958499078521800707319470062054328715733384233257216338392459793012560632131866389370455572388913069368391555061453326054033830346873642092391540932233200344709758240383781772286452549486015803638622614018108291056580051673696368455691090069124994034128330909743869013060662618921908130170854725020611896115723069894261039350368775691880923740156775026149498666678207472781194822967021189030734954028587168381888752483361582543816510698914877965809012471994991118474310364892505194033700209613031837286933469307163641244750140528765646914804669364233915502415615641096793188688409618950203681717356465815715519381649035812926078989430569450314430966957785210409831802122242343188543584767295605667984908597461737493030926450162426958337264929604889318839510852959451644135719255678940679733971611907160824249977173422792681472888882293653134905596997819872219864812674604963079585393718705202692713257539919617509882596095055708416333115664024941626264652129972938675653871574487232211568650778631304936130059696566316040391602526343403386341144486978611787967959259797791117345235375784463462964005946648549667248496378664940337914859379315071214544182820736936568217761230436442896889482790513845501315235153405214032913143179163720473462324176380848574714053002242856693707785541259949534853103351324888734503549294965854126935861936608307537886668520251354638220150421474227302384852091945003295737362147477326420148493562870087956659359117391837275973002988532102367361741745157672772498217252007512256470115970639196343026279723612798958784542751937550949897617622012753855544786949491694103222457690473048198223899405958925989603444949801953936127089611462201540455480634220922662120332529224971707868628558954616335290764519481194336842189270099937992428171091907698001648275049556812646149930054606875224572345547523879647552687927792459621175607457922522384415754462342270213561958488508408242575149530495148080245224152171994227745141924472581452350513607206246366124678100741500091574033127364950037673714312638408827593614577612175685568143437565914085697359906301360092183486449368500044260876062437547968173704)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [16949617267129180103244837632807022445070274048,193451303023440110634847745,143572283456779782751252831329688800949,11463933370849696461921247884407162886463049504,85080734143412217483144067690113290017,37931064005988006874915,37487801590909165719332,3179184781838709303914417508133,276866593758430267414859567,2466253420717066387046452350777,19797097640466065464010438124130108,106577579837,556418653638462,9817647000872500141910957033967423,631625222361400860412625312357990850514752,3724005336778040008708384902977,10223443762676832818368135744802629,83750451303846196448264086835042701127,551988125060936,560818309386057,552017921396554,551978998255436,560818311548749,552017923559246,551988126109520,4522104467393171281,4522104449676431186,12008414642787510562449232963063639,2720490848776900442,21252901243232721719133,3441066791841648479,265984932693971523392589668,2792548443888701287,4269685152475926376,4269632369475342186,4269685152476974957,4269911677911322478,37488053876026749898608,4630221644776755057,4269924872050855794,4269924880103919475,229723062540984056469475188,297423793991205219368390517,261155133346521670568660854,261155133526670056931217271,222465965343991384744152952,261151591571659518334750585,538793985331067,538792911589245,538783247912831,538787542880129,393639659982723,3332778084201680774,3332782485469417353,393668919447434,393664624480139,3333057393710485388,3332927621004808079,3404994011135889298,3404994011135365012,3404835679313481623,3404862071351431064,3404994014357376923,3404862069740556190,3332782485469941663,3404848875600498593,309521907705524752689811362,309521907705524744099876771,309517479838120816289796006,309521907705489559727787943,309521907561374371651932072,309521022117658833593454505,309521020027724687729774509,223669134248026608568684466,3332804476238843829,3332927624226033591,3332927624226492346,3332782482248191932,3332804476239368125,3332927621541679040,3332927621541154754,3332927617783058373,3332927621542072264,3332804475701972939,4630177654647836620,3332804476239761359,3332927624225509330,3332927621004283861,3332927624226426840,543220754501593,508035310178266,4197862853926211548,4161693307070861278,295012731618618159744045023,37045314008274439393248,2515784336265288325215464869859,295012731618618168333979620,34831632582670418071525,309521317409705596817264614,37783111678449780805607,297431763849446150641569768,309521317409705588227330025,297429992097112816213446636,310731423748648021931380719,310731423748639225838358514,35421513844136748568565,4576185047927902198,37487801487529836531705,280497946928769688545808378,2238410804324089790708915261436,3657349532366589950,4215815705018683391]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 58244511833068130701450215055028910926031764016550580898451298942583874699779513904204900396509822048435969812788288928128813495306936416124654550788795016772187073959559550461526068955794643199173942095879283666403757096385177076298394402130989134082583765071877478264544755377781515759288835317068962686121777997437576625978892132787337361826115375337356061211813473336010854342021278967476922977507666687568113807333038917489037231458307984503074356142331322858503238476055003124157750187371193619888296760480363920833086715962016279369770228938755438125612435901456561476372790623604310747881190870867940717638157544743608706183072633215793671577565575323375937207454620913090339517904930305237253789854238970306786528441029947863078515006502304537088361984377837027536122993084010272082109684445537210975435895565363750014448284770615166882305974035025110062723119448114309508937080635292925985807079560706871401965753857536589562645542000471768726343546276131690071461602170629199869196791683891853159740241783308182452064236593454806483527108308853860147069023117357833273886839640391586041235280828552018078564913926451794381900329883445439067933101628156885445664976108365500700212767595093839216753674640936815083911120684934726645387494336644207221082287642088242676577512924890486094462383610691008134349090607292505570805539137905113956293602737689243503722418463135889642413253244540109060137777120218485982699542481765385886043995270216393536947294613714857956142196307512944787048510066932081866194243804152597565648273493091832636902680743809876047130162696016824282911708795479359266286463407152364719421546233036841322407947261020020735969900372018721171507367638294742799485248351828897874138249161717911687307327683498051949784866507986236213166344073677276088468839803061742460724544668054772983527133564470385377207506338002434190094135525228060636023863344981239972494994678628695662068316480076193909467706311926991618170008768907427024190556038337811195204030214404504629687987775185433462945381084803652225237112713483923223957083043061833199522551439961545301013670124302169340989649616153152148932366713819811684117814649000616694752830869343904580489393210593085969568163663650657541137686485686926268210657003821004257956897197609140386697167378041371088936686116915560229277162048823153481274612721478867731546553537790518971296037670143712077859841444396725953259305838936213709647726141069106451183525635421679566045540438333826360647196715773826827102471612077306637526247022594237421221377068131642363175347657403593760371062915892013503628156147733753973422742979471867417308988561002890640661477289559578333129645877681729932335801055720517927969688673057586588841110525269819626078865993207388729299304673632078547243696535414056266017774839850142257519992284195825283251257961245258469591197004774546279976289928315935417066534915579237748838515694473492658348060679599395017552044060534548162243891253515562886670428380100500718880432643770528465857665863394688441021535403818430621868596195938142733079631856167666954846373861000638751055518815312177580017393315992961918899045528102851240696267846364091284938815760604750185564952038269133946973250128400)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [3909388385118867458,3909388382434512900,3909388385120440327,3909388381899214858,3909388385120833549,3909388381897641999,3909335605878345746,3909335602118283285,3909313611885727768,3909313615108526107,3909388382436085790,3909388378676416545,3909313615106953252,3909335605876379687,3981659311526531112,3909335605339508779,3909388385120899118,32025277278949947920432,3909562122722037809,4450046872281370674,4017688096197529651,3909388382436479030,2436560992923785840925771288632,3549056431244464186,285335419725358254242680894,4197574774363541568,2468130936211656771,4197862853927260228,4197862859295969350,4197618762345893961,3909335605341081674,3909309213839216717,3549021244724891728,4341982440049627218,3765328172625973332,302267467199971058545217621,2535528502123531807892299993177,227305210901750399536615514,295005056800169633320161371,36455018197915733741660,295005647204097173703250013,35421513947490841579615,3765328172626104416,297427631382417280946884705,297428514592096689406627941,297428516934219210062254182,297428516934245598341320807,268413411711666180753936488,268409573888082166671757417,302259497161586142177218666,28042438072833595494507,309513052259448694551629932,309513052259431098070618221,309513052187373504032690286,229723652944902799149256815,262354761052225871796818036,37487801487528225919095,295012731510465797989486712,295010370147111172987048057,295010370038993982719676538,285338963446048150155317371,2416724938666277152552957956221,17038689937994887291349829056909439,2535596213186131503245490573440,13738064908043070307673573819077935741946220673,285338963446061344294850690,285332469507516692287606915,227304030166014491901710468,285334240503034159461453957,265987294922175630145376390,265991427100947726281363591,265991426992848141084938376,2535513995013696441138833281164,280497946928765282983104653,3585291937254789263,302263924956694953518256272,4143678937552441489,22876593072465030008980,268414002007485336626483349,302264220284744117965901974,227301668694507496554778775,265991427100947728428847256,2476175088939250094375001018524,37487224850845471068320,37487801487529836662947,37487225026767331512486,2337443589319790573790262349993,543190959214763,4630243633935437996,543181831360686,4450068853925105839,560817237676208,543220756664497,543190958166195,4630243625345503412,4450046854564630709,538792912638135,538793986379961,538787543929019,538793986904252,538793987559614,538792913162432,4413960886699577537,2720363305428078788,2720497454436602054,2720497445846667464,2720490857366835403,2720497470005858509,490422724481230,2720497470007890128,354083282637009,37928757881468377682133,267191054626503544368189658,393668919644379,393640733790429,3224953407783391454,393668919513311,393664624546016,4629973128035979489,4629964325499457764,4630261200082456806,4630261201156985063,4630230413756879081,4630230414831407339,4629973121592479982,4629973128034930929,4630261193638957299,4630261201155150069,4630186451814732022,4630120480041357559,4630120477893873912,4630230413755830522,2416681417336843068103275729151,295005647204097169408282880,295005647204066383082705153,309521317409670403855241474,4143678908829847812,4197854083873394949,4197618754828652808,4197618762344845579,4269924863460921612,37487999839428291088654,4341982445419254032,37487999839433661763858,4197862859296887060,4197788104585793813,4341991242586018071,4341991236142780697,4630230407313379611,4630230414829572381,4341982440048578847,4341982445417287969,4594162040761569571,4594162026265923877,516831403200806,4269929250501579048,4269929244058341674,4269929250500792620,3333031005431025965,4197744124655587630,3188915809838977327,3981454775251980594,3981454775249948981,3981454775251783992,4630186444297621817,3981454773641171260,3981393200990015807,3981454772030296386,3981366808951017797,3981393199379140936,3981380005239607627,4017696908396810572,4017696893364425037,3981628513926861134,4017696906249326927,3981393199377568082,3981454772028723541,3981393197230084440,3981454773639336283,2540197327416480093,3549056431244595552,295009779743183624014025057,32470161110855148261732,295010370147111160102146405,309517775202462693835428198,309517479982482315373728103,309517775130387494726553960,268414002115584923433718121,4143749314887602538,21253117435799869378924,20220009565928624542063,3404994008987881842,212691814095047421673155709542990500212,3404994012746502519,3404994014357574010,3404862071351169405,3404994014357115264,4630116081994846593,3404848875601023364,3404994012746764678,3404994014356590985,3404862071350645132,3404862067592548751,3404862069740032400,3404994012745978259,3404848873453015444,354068514886038,354068514754968,354068516065689,354050261143963,354059924820381,490425408835998,354059924951455,2972595670350057890,2972595670350188965,2972734221700452775,2972668251002786217,2972595668202574251,2972668238117622189,2972668251002524079,2972734221700190641,2972734208815288755,4269801718156775860,4089701713528902069,3188911412866339254,3188867411731567032,2612389060799123898,2612389069389058492,2612397866555953598,3188867406362857920,3188867411731698114,4017421998009045445,4017527552736055752,4017527551125311946,4017527552735924685,490433461899726,20609344889512944895266045648327121,2436561007091750048834761019861,3440890868370461142,3441066791841518040,32468503575061882884572,261151591535423987359961567,3332804475702497762,3188689285479158244,3332804472480748007,464018068885993,464018068951531,19797097610240706076081500281557485,3981380005238034928,2792429696632902130,2792548452479619573,2792555049548403191,2792555049549386233,464016995144187,2720497454437585405,3549129003307258367]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 3088543605326914450822842712915703437073307771449698080603313043540642823237376986382777949185741270289131098208616403433890218863457568431029388993119705321233444072960818623232437722061961369617332492769457617603616750360790206507166393133661789756165805766962847000352640781609417819055822740675199852392500830925695925611856273471537150361171703953832354668425301243066427935468793896533631912984343334837106746701348923933860088446844327927014240303848626521251139413201238546166895623097270592770425056745569673686866378285436461749241971248068559362337056021754024584575669722609532536944435134160860008344994760155024915161869752665830669326207473277241148726549237604907805794666100981508630337000828918147863000332912330279102309972746503694247196179016331234666739839954986466992022399482824286521202878432181924957854632798502565305584194322527664846998904751322696136272640007862567143603816835683668193333491428862366220853079496598661056553138117208561815815920107346284815077330586987759917794607702202389555626135389135102294059376456512487723951554502461743058444924375891947676105553130912149651743140214540030916270615305482088694094764408959198647043521406247151565946390801588570538991430147056538607951553733955701648935547984608151448842971327231305813890871644823292317753702973162625400812215083595095201807349893554162887809473547369188284689906049473858732129134504893429161167337561621459437231207438311746258682408443366543979420205596085140527316670874828045827367023765248715894127628597417928046863403186265571059921732302652743763163850878658062561185899396158538766793693145774215884294637861056317124072823558791667860709078487965537744533164507141348357647351153517446396908877506338613520139327331939421942610308813310009012645297359558472590290333171988529154854876217949726941901893509279612771105858739226939980806818161944790306101764437328340151819132632018504634760748368061028262666148171783927504725628192723587422099804402157227209376632281963056423525124453021650138447037547303299109654601536794651908226961132339748697272068823382376209396086045425671316113297770854194449445292086653311190632940012218457015709844382799646687822759187732964329400203085373011513114527087607978591876124267365179579205625686356594098632614706176521549317176900784517067328838046281712428666262062775793302445901821038995773535396000797814271243739981260290986307605544816857001282708422125878773717881997367312103362540445985659172143646078708255920755601723761894347091522087226685994391140734245950900271753405498324142504328630100271633792637460213912028802949319797827683959584267249826998246227963030048228173748804794951836427819487460877471967353671633008099607905018503400378786836310444509912927510539230859418246013208904106815645771613374494413054213062384888249592371847855039261265403471824835652658626059349323481071911456501508980471676777381429392589189566909023662647464619128181332031615314534440428882080466916241717426409584595409722564834665864415821845864432292919496566293500304753988746881795535737738960273895282976557261241837593892532283379187853267740209325965190308963987264643054698421438199743357648728097367442611964713126855894278418972568200195042458443492442101556875732522024737022478936706888937135261760858559206081560211600594668776690881816525756428282305358246958107975752157811142731599863228847616084235891392571786206542567037321593822521228007150765746853018975171724236906372789380691544697679853220648425536651779224880969649689896351279307992532403906109606087768420209014187317613361423256301283339585416609185373114041610174708933970770621361474754963841622034917023867203592829591426306482111412525471208698565865493156461018866207818799332046979578693795492497997599598968707844766354776062)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3549265342749102593,3549128999012028931,4197788097068683780,3549265338453742086,3549265342748709384,3549128999011897866,3549129003306865164,464046254608909,464033369707022,3405062204747043343,4269788517574791696,4341859285082722834,3188924607005872659,4233759698275684885,3080820601482793495,2792555040958468633,3441126189897175578,1328605933959319218828404272552962071220768,2416720115655295442445059117603,146227087950983533529981225863801492008,166835963457329083594048145101543592492,2535528505667036074292213469743,149920969902723888268988978,297427630913880183925658165,297427630913871382463140408,170824621822409535507027457477681893947,122301957790520168120546486126290293309,261155133526665655663481406,2179001769039914213052313915968,25152079655010832290711485105263170,18300143013000409010759,227305210901609636278194762,2416681420877807277924267479628,261142293385684899012203085,2139353836087882386913431933521,443029380289700368212242244672960682796979726842647122,19797454172026588813319276120166996,17525824295213841571067930271699546,297429992673582371052737117,2139414284149930737413307388513,2179011440445588301401633346149,2416724949292538564706288030312,2535603467921640862318437749356,3495186971437519469,2545485215765254713192874398321,2179001769039535822719464919669,20771326773466518286270994748166778,2089865250507854064405141803645,120904979344550508052763263,2535596210824948270608908472960,379639750655021936089682561,1465841911936298909734721999491,2139414284150435140571572884103,297429992097121618748265098,17525586639744207581432815928758924,17850105193403224405859148541743757,309508623383326412218061458,265985523782358233319887509,2179028366293011051304884851353,261155132805984137472397981,20771604154252899341891406773244577,3549056431244464803,4521886712549200548,2535523661107591056144028553897,1822462948467150122063806485165,20771366469758272999119128709976753,2416681420877753217133600199351,178938731690652498918265532,2416720106504557416396828332736,37043296105338093458116,2178953399609097936182470005449,295010370147078157573051083,309521021757150925104632526,1238017419540819613216123671249,146230008974551214401218438407354471126,222460061196770348283220699,309521021757150927789970142,2535528502124540636199600411362,303475211707177900072784613,2535596196066472119138832896762,1822462948466429502142962094846,309512165590534127604749060,309516889110017674211250951,2535567185979880917240222864139,2535598632218290346207700865807,12982208018471707994646342410851089,18300683497736009831190,2545490056191998541689760404249,2436561002369383513182115222301,5983449309916810807287837498557264381515725521234943365918,309521315175629869766955810,2416686261895963800684104799012,2416720113589260079799162786599,2416674169685748320179273356074,162183666145593806471013618402884604717,261155133526670056931218222,628616705453527385788489382037781971004629942610613044,31878640163052554179383,1238085125142282345024567825209,1677057731274345581802567176123610146165562,2416686261010268033105864053565,20852793179936813270069518511362880,298626520551744424276022082,42185752994408827653242380985121513442472131862112754341958469,4269632369475343174,3387266302098278714205171077960,2416657242362585947632437187404,2416681423240665884809019413327,2416674169685748197033971176274,6302382014662566931640207066522772163902247858790628348760,302264220284638547669570394,227305210901609636278195037,1624356267322270180617703281506,295010369786686834901406564,295010369786686833827664742,265985522881638309456401258,2416724942208124136079227245421,265985522881638305698304881,11151712112845178470725480090967668301411013490,168828994580538973929485319190997586805,222464193483646423903523706,1822441187801892629188895855486,2079954476934089608549567910784,178939470263020967487755139,98373014081428945042369147905367626631,20609364645776032742297244255605641,309522645683343297747833738,145085857370495072814781328,3495186971437650833,163513948925744749805814963307097707415,28632319499235529216921,20609364684466381912979377130001308,178938731978913664618353566,20852733816849122765964839919571873,139217398074625611017680020478650383408032704910253,178939322274710820325053359,499231700079536,309521315175629875673584564,309521021180690181393109943,37045259718771126129594,178933714176238056809190335,2416674169685748328975366509506,162185045389065771745013109322405270469,303472998097889054926590920,2476175091302162770863695352779,3801394362704352204,265994674376409836332667854,2436488465935195234675234460625,229723652836627264710792147,2337429079404590932757045990359,28188804814406493590488,193450860193478337155191769,143572121128168637125428262566051468253,11463388903776176490299515519914707708080182238,178938879895126626464977893,178939469722547230761964524,295005646068923953578824693,2486078611616013467498660910072,37930595356719589774331,151130485946062688366646269,178938731978913664618353663]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 8877177360060601238335898274919218107432917994759471074996012972239094371525854335757581797579890388836770806842848161238051178816018160826880458395269134080300226244525912751965979581909408662184003183501768804210215407127715160700867375380096117859527485420921941009470559135028401588235984968076857884589797141016372842329065226308155896165341740535380072208704292940069229922750946341388796677246845262059381654369060992159724941556826675151469736919185068409265172785970099898812713370790710287482971897689470177435841171373973018133767584005303491912051246235886525669325192947330010431737335646077448424834599764433429912296992689801052294498962895199163770167333812723457190480328659433818332706556397536667887831135149716952550262577702364861496425070915333836102427833456204912547494786323576057525500025453594742428210367133936119002555521439329398297889325541697555595507966871135165283546970137540109780498332958380137882349917396658734412215487768669736329141201686892175452775374890368244361943768122015809184795039701067269706963639058838708800242480150632719252505583764914672030789338160283141978301286613508507093310379455369774467644311596687610331106092519156048286105748452692923024636444726568828761939708901479340849907639837023220910797786830719591325538846266632522996127343593359090512511602459294859132219464494176792158488603081193508601601039102471903746273642584121072712628080502058837495388911398792127391845311334079330843390219610616285785102434578060206704257116842235269925396784850757647614442384491176439597689272724355165111491719237689375282070501107538874952673961793277732562781107491268554047463308904417058587313674938561486750374841267714330223331735281430151135187213000871780646016408419063141828718971305437783376481241928388023249449965723314730802204708023506803356001712259079760499991320988572930974643569314454576687136544782181773464405737566504192861993326684602911807592188545587438832619686726255389910731152331799040400481691342426696653528711742579403526349846962585848682680194891438199988586851850931014668113703914230287696464391180090631952490627027372376037178879263515888536148284852871523754756158206836693855466941643767281319441200538941094702011437157352465945665616490051918241600022403687374984689186516412543712222253087165119911525637427270247659906616704022186474062962736894610241913177086737696152220277907017101768710867172874017959627210831908264212911594960649725357526382263180303329029193922666108335031778459753411436920457171333852614661099044986740911896097005917761083814414025783439876766487499266671737954582985584954973009003525389374674556017271814936730663797558868081271281940701930417923808389544333781795777787310923890736989376702376582770820212217505539000908205866432824285486955243280123488456895003654862914605391266801672537517916161360542481835284674956171947372905989832631495993008245252587847458851413549512131492256782841290490666207743825566104779820807196505055298339541552222031384730984004786436654801881613966726573660164949633383204153094412098328044007367690118779037450117470886285549989838520960979607160995042184969221884312390250067200719769408900380111697139357026262280828439722364473107954226718200942975198288923035430839535033623086947559030055445180125073347413569851493594776479259486003402590115912134399186128332030480382)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2535567187750768374711600239621,4017630898506552328,93908081899734437808583147531786881140961883870220,3723947306567198486912553473045,2535581703126114242349537580058,490429704360987,22717160450616915853605900854645789,2297889959076888518377915175967,21842746621057701401633,265985523061839476136760354,280494994891047207565022245,696981374021465526447269196410940669350951,37781093810695121949736,297413462301160506066228266,151124730435830696656524331,1238086336871952998069880247340,20609305285107522151037529075504177,37488053876026750948405,696981374102832854189254092314735495238713,280489091482662834421519424,2416712860034342471191099102273,280485549059229548549526596,309512756606876441392731205,28042366006442390672455,32765381086824289358921,28189219284110676776011,37043836647272461489229,2416720115656160107183087703120,3773396000105287877533650179153,3495186971437454419,19797969284456738140046415783547993,29075293457424326677693,154206431515685220070107907631904740576,215210638637941476102526245,1763024901619544861321370948906,1951215968469362980620376626513,154206431515685220070107887840695440724,3773396000105323967912179684693,10385792149422011077337120007935319,4215815705823991128,642515589602803595958676154051202298631514,4100204916478988746560422630752,18300899646328599663969,206039913505679740117301949739347793251,9817835181057098257368820416796004,37783183744840985630054,1285054444265376167477535248482699406366057,2792506679895151979,4143678938357749100,295010370146974804017304941,265985522989773086005024111,1584742189164767547331895416179,2416681425306701300229326787956,21843124945411532182906,295002104780443966178612604,20771069296448555833488975456818561,475117587692063094865024387,664308283810711198603814854661667377960338,229723062540948864044324243,1822441188097977388658890397076,2535586541190936327033642440086,2515775864781170767766427686295,309521021757150925105157529,4143749315692909978,145085857262391080982435227,4278468282136083506145896519068,26611551472500956390102687026042269,2179001770810963784696173843870,2178967920002462581837290952095,2436561007092903023125591250336,664309612308520435584188337802003962615202,28040672415461680240037,2436495720374529804071376508327,1393962748367944835775583965470762000864681,178938289076903114400519596,1361292982524947149115830009910403412940207,178939322635011994050778544,6228798283457107670496273578112320981467281335130588337594,18093375232552170216252707944682985,18093850635377178751487886100157933,1882542386234666814035141344689903555512073870737163730851346761965204200467355135]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 91651027423567812827148650491831110640242027116347504836118108862861197077211589241565176559843734387755857853753753333776284463726476429279384647830787563809481870334985472312429220939667508609744443054587149396787486768221524628499758795432129033161377513653949744736931801952177650716909093225004104004573157703984389168073235442504162423857203453463443371520703605734850859800362939943691660323964928919465297029539927124004914145957861941655112551551012910734624083889970672163586482838596290470795527139637314205633611824220129852945530660088430941135047363027527657379573669898427811757250536552324253003133360186065236878150712116799864708401550625749960401621522807324129670558024741437640365041800004549190763349691408812364706152373144534083071207618712498319440711632585551753011126597752811516270643601107689032185671238240164677572267112168897938613212954701097328772739855459018316696862193802369182149336062683105638941046654335494579108449727153979612909166261761645119498567266468125960289444455585659199422553341891705977927783541681846066402985941040476084879037539316452993248252832949951689594588210925896997687153594740169391071624333571677726031298261037855715871292026529097662416850223190405853390824066972669149589895810586056147900663909142993999884868630123876001554521842030153680283176554059866050955795444667796335086451296693636968397527871141022335573804466236497113744133377933405133092134409365879440582656170139825230150908161462873659886733368334719909675950679913358451240084895024704774919542906337887608807517701311270755609777974766855224517762096080309218687266063104608334177999448373793046424895910429926534033026046019024240185996687235066254518338381416518381566137713464815007905721400478026955091640336045000249743034456883178127859355806995163906555046938256568453024391931283730143509235471459601319035383548884748247074462040979293426950829273053756048978084137707010401849372485134148889759006459367652111879171290495604343920160365018490197214741431679292262820585390403841624058124469816524632278990081597790757908961126952710931096495392766941674023040141683821466581448931618790767190560832495473266165936804476883061539840182369937245382483105478930154979375781284575212565926752072214707137498914138810658447671939916832727181718084747492903087762274568563743513822995195005539520430605763803440188058672390582893291425381039770221404969989286715732622140005342471629523212305282964654250468266440525978329038065561911339095987524512786907001774756887696213586677011862851192441862690262428713062955931526288884275810797955316553183993172971949370288367434292887713940485307751239997605457427932430290104990581765011559371269652538152212576979978572703474149493578439275991469744255296583793233046973860934056438643870209625506370494435285136947044364242183759488321793864796426354409306862916082044128474935427877127763952352240199417872717278862102988155273113572849847874984144218035886077827054846172304302702762654548493571350744993456754594461931526677633532415361654223575875506767552532089660601708231377003857722287129290587392174342883028512148374)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [20284846123552480870382652964361808,186106929581523758402573218820060305049,1881896164924355467269044065955,1361277692589288481563222555149200757511893,2416724951358573878971525256918,146232118226246098433841003377464366808,5395012920553248488003091141079344993693495744827992594144,2476107382895786019169014339318,25962752021863400147132927416751864,178939470208900802924173052,4017630907097405222,2535530923518675481693727512424,222468620774233332944099177,9947335695367104242878184421741333993921370043,3370360323095865597689605141761921225370601904005707029488310993049541,2476066262740423149086456567753,81488574217909767325145194973944196511580117981161,81488574016447317957727418682202258401873829484540,1399404607620221025763011902310907373475839]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 102578092107077794135594753697399239538846830191411907668815691044522280154708201934972669913923235858211057054951044335607632447945470507866327794180609644643812593688860164214585520218389995759454974861302471949132643900211486518691054446017805014930468734180869361841512952671097722083710802034200823643050656302678543092602734421151103762084297682290905171487983733366278887662162752704339344905123686505733405742639714031226015574518376699373713409637519180036546936826730212471541506548659001213652118436991764668725715221896423358558616882942875062647146777011880660480913861671295204074196024268984146833535978341419989506619153672934534220443465938066034933740269853327529763197180216088045969703679474629231503235760049952554270235331680795082753476804245015327147825896112704155599241609091085830373974548754458837993316361528070554687342317919288401882515768142138404279545592476444075729141706565451691522692520876071938675508024288537273204402322461802062404300146614883054197226524940641910989853649655012666631925518819176834037412026699793136501987248288932037492219517792959713826934251901345223293753502324244606621914335373563947938190588879872130404666439623094717872354046480568313554137459747441057233317455854801195638745641626815836671457349837789860003276151860811457928346756181376081877833479382956494071287124922588748314690415898734962742823392523135101180915717975689054170323135249801156552714359805502465189652277309248157521159654865785180910699928350284560634255761431928584505491253046487572068277062153655723486997987503115907696746283953060314876542355651016971391071474693742729563501535029648251924680429917119349064292163010912482534768341054225705731537149899706626047606137069366739288680759676462476928310627295691885326863250415020265522365584350732898821752623547620825443567118075930623220445149041904802350899795913836443246936122108205236153051472019546888020192972121807000613159581126180249736391032995603024660983585583773197664489351567937194663589247354526652500459161331954048408888748930908724113070453337668441495057635160217476507368982055640121892594392853229723154240584163808527756011615797212440073750671054761705369528210776688974603407639258491955143160505553278500141569346749551075840687483927472310708283939570861014204113416567838187993459019447193280380901372852561225912890367870798612194007694421045510035233696706504057399547994077056025156581471725399513132694035071038596015710351753275319860500762326023594779625988687953485712806233636853188604039990471476534624482850317275403081766397785811304238767919916288865554064442794493840846199335540864302623686241917929006946906545029205187241712055854973925406184325254529427089061997211864148338531480505922836412148308218072555747408059809229070806244113271794817098260774136010239484779692924193192226644019964036416825093127960489975746458413823953711046689667997085066941380594709887670631307299930641)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [138848231386144023643612690327096993236724173133829,163514841322064001615516551476487968774,37782823236932497725449,3763488852275514107713965414411,14361471320452513578965074285844496,25962752021863400147130722219251774,2416674167323700242480461273151,2069047070233648771212308709188077734221893,295011255230437562432772166,2436561002369383574763356313671,30506576346283102458340553564772427,135411646656250855805179982,37487999839428292139088,3138925056693471414400011846984430323151762318445977196631,22717259502745167768594296716548185,2476107382895605932360134907996,6963935140874275208044564873287208445177471975120626145374,2416681425306701221066100594783,309521021180690184077531233,2079976237303190224973930977383,2416681423240251547046231595118,16949894935546015072042495780545714474511128691,2139413080537926478279543117941,1198452909998216277753498851497,4197792511221356741,295005056547748127702669512,22717170354137377494408116400969929,85080734143412213646149192186953717963,268413411711419864377481421,2436561008569111050924265920718,19797771187452755993788938393901265,19960307770105061655554226804513002,17931115961765077013583062946437491,21842746550680366242167,2069015164136825738991007260256073388808569,14274164812679692732877399520326077759037430141,25475914801686683556469300731500926,1328616569243618960604678344479344942143872,236967761616186630552705409,2535567196015630295673858185604,642515589602803595959118929954367221750150,178939322274737217463409033,3723878398533872664338930391435,12397509179584054876560,105504954769,32765309020433084537235,3179140042727829389192522029463,295010370147080357133572504,20609344889512944895274841742268827,2535528505667036265609921190302,2416720106505278036321432656287,295005055827295342827362720,78431835192207130394805684115539188132,3109815400527848093798171072933,100366287880393009626209455229402798502,2139310312397373206796565109161,25152079655011275426918013111949743,483588923893469157390244272,78431835410090621938130685643658680754,2179035627817570827025668659635,170826081730042373275391827517176699316,26043822270588930328339823767509429,1465866090304901074743108327865,116931014555997521926779268189154144745491400513989,696978715159825769382768609779421071464902,25962752060549764298613802255964616,80427705743791370236708110361745611213,105504233934,1228181600695928610523225807322,28071815644159003523500868197341660,222465965307826231103478237,2535562346143667053300809357793,696962762476705602483554040788497892039139,14274164932311023778711394188835326500560755177,2139382853850444910465632721388,2278039395347136185531752569327,2179001770810963784704763779568,297422907826676220648249841,10223443762676832205735637024922101,10223443762669895779614957834361334,2179001770810855546572512319991,309521905543497822510668281,2535538168218074989629327956475,309521021252756572595968509,178939322094522852885551614,25151049593384300097446884882045439]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 109466144178519565982346675206128987809258848056492591019463332018107198633959178436511905820383949844353860442922268047615411757404649807349443925775178882204329311509220327828983588574596548906294201263770356906113388640992244483711760420794948219599789417245021615223940284495083887808362425282008193464577178092972469238628675612110594354455942657912531949445626875649312608231044885909672015073972943115548335869415504779587238388847696233845044096939120710876080904387689656015027877804778339112370194291885303171251533012103811261770962003553501127738144874044342028319283870866457714036601613210294760034829001893289770473160558513228375930216272471393893947174847157853032530957697396865540698373587021604124292651995451793409877165848109033982905272804247402430608866435411243500206194645206714887356287698482444557792867961900064481973039869132476569288434296787782624161996525231264528296398192131372911364351328339334775679286771999687374026666234316812649412927577186498436180112150135409005353317099587893478611699621760824478716501560187245718019720442249207673828650153983050685216255758905700692814848435168310255353288846578274385392018525613122060702088388933065292661892570532326178123138821269014507391813318243828746983175827663518082406673453432134066228385958857509019768168457345244343495649110210746272729596908729342950654852058717785195785666505024374896552083287084424194103001613975887488058088568211110924717289615765660715175075050174683068280309921519179889001717341301056283076351420745363063279999405380828283370787991454577411689911517837314812320332247453045758951171874813000127572543259537242038898053151514989008610020179109959447195505580004860048763413859806007474721527036714017733944297794905810866469099878608032572809939882845681538312777593714455555670556030022010474418080790378813549589212181266232356909454661528036081129001140493510513430149719708779944610658714500637076469880089618707837285194513390574228276036857448077525243485293636408791958097515203178494489875225632403860496645626015703276271582251740194573455967211579595321630047114480729021585112226116071806418770046260648382486917070251820352241641149142626049133716981153567676532398626234600682216761704073956504733196040381848352932872771767121321431264267801437654994432840412707030519575916543311198622066805437136575076597232168183823084324286395544367234587582777383351180700918864647039862315752077062624076910958485000348337153533968935128153179060081375985341351941400397741202196367868548595117402787715873236586800822615626324280720285641002506187171369051764758864778393519727870795158037403648932019644531976377543812368089703821234414493038167423989660037666491161294280749297477345673363748225908547175487475486497561261949601987191288205303007488846688062372033911570823904930477437879439410445123438972658955756151259409943651866973101016776628353907276857319116741836303221649783899864429574745894856957367470307445192249927169407900982272841502061288020144960031361546774168824770203374495255032002318477633418129753403101640058321329958278410133488251829076050552747226096288919997925741807533244310)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1366656405560674075246186033332935849630216,2545503361459618122887235000842,29075293457421105256972,37488053876033194187278,309521021829358071516584463,295005646555328109182867985,162181069482137952971764469086854896148,696978715159736605054367635849205708020246,295005647204031173477685783,295005646555306118413048344,222468621566915249094482460,302259201581102276361804317,309503310144506451200989726,3070322219674024808780246768159,166171349855642718747077261668211644962,3387150241825286707254519355939,2416720111080502885773590813220,3426735308124878359796177099301,9574198631861074344024187029117524,10385554469774746913759484200147544,7870476251750259320011713617222236,19797266032951667247327288027273895,12251744126024537289865900541795036,20609404303383342395664284370328354,19797097595730939549269166528420669,1465870928074431086284298935110,297431761831516819572939591,20771326821827092845639142153673549,31879504854181009316694,265995558955293506300828503,85078462206459770347500062467070811063,670710146554808,12008414642785739458847573755747261,12397509197177315580866,261155132878085717344607171,20284846164660239535033371198184397,12008414642785739458869563988302836,12008414666966617250591757581605880,149920232014939937865325564,1399400616041495932824357179847802583669759]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 148328686143365305437735847776741065430036553273396291108367023795340029775302382505844131043305295442353147328917039349174823396156665009632021517758928393028603714245362645726758458220851633965727831339718794959995178608252957258982356597910800852643274311812717520619129547748186067656949373708637738288376984300156200367431371907485824571265941314499412263347539430896732196481990970929554802494525575041190385230230392626281925479829227244182555269047604830581932570651218310955636404564128666751263510919963639967566416233433564361972187048853998646461430210309928878387232192848246061674552217764737443612172977921582630254130365188298142245349088001806789764700931532348337767585698201531580123442051982903129425953799222327534652185271301302067927985789529985575024560301460104648693853620528312725628790996242111535634426072673969380847420759582049300699846443099040066451544524989528666035506661338318115190611431629516626841453088885014989144630350314496371189297741160790357546407165471956349397367965434971089894929918885116233742141048973385355873169239964734476401515725446931346385327066225338156719543166439363814017370484289254019318103064564394991845823061539469971282628262017882918259135441149193468513379710794914891151312687230538572871406111758868592702700193451089416814691075077574787948066355638490676243227603713644635397235915261470281010368888407282394599822479445730705268641306211892738039613068505069987514404984754002039294681251650622768823714627546536645011755382493000336454821546486826990576505606266641237615635057500299361515920844528406792834495916795602064077728031083548597895401595059186293108434893724443520619927010715570677306029008596486638561440899709116712736224955362934119688863296020143165768005173366979345991261543499812827592216727565882000436263647539808961213329862846229161955546057819622513794522210342996560783553988535985085757234289800740276379855361457508124785813895183246163887645033170796147369095325043078260735481285989887549545229091962369402637726627727756486220430808765449600269364970352238477648011874724994201713673309945734439094860989854844125681694224958638068969733051229085256099463665832877590251461062509616591077755791244103214421885834971510800246159338924844752835332894777853472974760971985133056978946686711602161867758997901024840787757482654270763742842064758997399531505006068169885625780902258173762819728689753125259593421246416817769603331176874900422982092743482451663466167802972877990301382934762060302909929299100572971866635980639905028894212934903924189035737281317134823029043554773512191929110143375945619939384719165984815374971849442805159199931816741468827914538598506187263089986975654423848081800334322054804112422810848139332963425446367865251943839306794320727364209132119488695037160307397881087656557658874696460278785069992860297831790284434096296960611913924792903688028189519048092945362581310315444089385915047086621581604834517638916573697118354273453035122)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [17710387678580137286714,85080409565408418966461464134600907835,295011403236806095549389884,17525586639744207797638584466070589,178939322274710825962200134,2540331475619601482,175470103620547844703319900166736370763,151133438127713411186744396,178935189951836730520656973,21252378744308864080978,37782246776188785286227,21843197046984960564308,32762966897912428911701,31878207808685253286999,27155841325824199056472,273241735463755891684564057,309521022117309152653925466,302266138421798227347397725,454574557099129827499990110,309521021829087574742719583,2416720106505296052920844442720,215213000686023576182873185,227304325205736502773570658,413484656017843092335615075,198285677523651029346704484,12008424570486931767867327623486565,215213000686032372276026470,302266286319908840495144039,2416712852949855918984268635240,149920969884702892421831791,261148048643691121528822896,227299897266538897006287985,222460651780771500185246834,309508622806799682773605491,302263923407232351800810612,309502719848691695522962549,297431761831569602573524086,309521315175594685394345079,295005056259497958461824120,222464489568375107572489337,2535562350276674516314340875386,309521905543462638138055803,303475211707177905442413692,295010367985055658996063357,12008424541470350265268474598939776,2416695927988381314175822748801,222464193483615637577948290,309502720497236430143380616,178935779851259950052301961,413470488504063318486113418,297422907394423020229254283,154208784275199243663877065721844620428,1634259787636913554770772122765,418302649899564488285150350,227304324845382561886461071,295005056547882268925811856,261154395440589170500328593,2515767405990574957630271675538,14929438206850606405969058272271507,3763604910925246681575411571862,2139353837859400339530373061783,2773090875319447709643302395032,3070322223512064488612241300633,2139339327207411825844132142239,2337511292707806273898528398496,1198443237263547806413916920993,2515779500857698291799704100004,2515784336560472206402930367653,3070322223512118582387451681958,20771604159077976953489884351585449,20852614968550833735574727190404266,19229903306035250748647968203234475,162182691916446289610458438182898523308,17525893682730218840790175253814445,22718131052432099414376613625420974,9817835173802657499598157733878959,10385554468561983666976570370612400,85080734143412217483360249268320099505,62480856071776939824895220023915404466,170161468306604876275577718974654340275,81092481971254935984397990439313693876,2069063023484309971925847913134083127794871,1742451759360314054306323183633554145074360,769333742024239127397485897203254188401755143867227321,2179035624275579635935971925183,862025169788096,870821262810305,60212442717119233350850,57851259475684410744003,4090296558395157722405216148677,114095873222,4209138802166554228795532074184,112484801737,115170204874,116241915083,116242898124,116243094733,4288321017234252665027930905807,855428100021456,105503972561,881816379088083,18301332060061741898968,163512569305868883527751366189331668186,21843178979816605637852,379616137759744881664646365,309503310793119369769442526,309516888029109778882387168,374779844185476006260038882,413466946621105970512452835,1267801729533547834463727803621,2515748062439303189603175750887,1862055265664841949005940677868,2178953399609350168551149690094,901325534739433201659852676336,2178989671221185655926212680946,126291588978356363424028228275831463158,20284846123552480870382652964363512,10385554468565378372295882089356538,2069150763079607727253942176928120731229438,295005054638195493660024064,10385455401926031656809066318847234,17842458267687227871130036268363132378767121667,1328605934121578471479691593505517264592132,2179028365407495251774306802950,295005056259504555800550671,295005647204031174551428368,295005056259504555800026386,227299896762082951443668244,265994379336573462562364693,36963204326618577160878789301921142231922771983245169423867181,116070161852074501606366514,3801312996427980083,37164071582150950945321534563463787557238047357468018528279870,295010370146974805091048780,295009778626057802779352397,5575817928180277953270203744711507860341448041,85080734083962077393206283680437263722,20771366469763586093784319767895406,16949894935543094375338126303595766375351999855,98373014081428944009189279813713288561,20771326773465927630137472890723705,22717170354138705659981423488687493,2416720106504845664366239833555,2179005401720619421703330487788,805871731355065905696501499738607244959228,2139339326617116041886055423487]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 3903975626310814758298510904566172401178587826175364110506209222573760568425348997645166694868753446931036637210048559951494073207315659575437112604652546782948081634521051830213889011023076329638131648379899884738985120971266988756093290611981005094120148156437082314168670606633051160646911551572615188594253952458059280213780615193566577058548828113639275351724453222541479666392662663271767475593297328128887133708252915657877710906536094381835811913017630093573286326862140473958272709325459926959933035801234317491965229472839057345629685183151295297760201693929569126952028758487658715813746418888598371744296256271217942827153346345142170966642923652113161091520394033619995758262196477058539622554271188756118583275480234600074517014469018667672485409959350920517269476073238377590010308347475959068541403336549901287205705164636049385553163217523234498755855512633810405648279293250821739992382274766703520122736275898924428278759017699590669224377318322589149501041031282644500854482105726057166743809525514649165588046860387033227331370506263841018112569337568562332350412700127357677587688072443118896785167568313475059187847420188043227347036559288240508246577663192722926344172954267786771562559863964635328592151517076331353421302798873777442934092265716745879362968355816290862076869306455200441630493321002946449611183713899076901053645574010705926591213285567421446173642501327141332881350506585548621149973989579441363887957617910331563019860830012918456113972600716091190050092412065254024504839232355135624586231664776482662835407174199365804023379126390083796245402436991082302025776385633617694866633360298040043053646151257561955209544170970914306577712783162373199626112311612915521253113348607886890899958546188124374710739979984863886398018245473158746862305092996885018810341751317687519048331426686033315609093923514626083731733827033128163532406888502823532626632625727012380033162056844675700715620188411794010960605935922823849780392273349594788009069498976311026378859407414595956567421589432270517609410506864972470089739877541884145457486666479580127651690107910098726131705096068495202790169251528533841393112602971642704197092586724255064291804243142356276116115303552506822395167958189511840260674993305537035253674187318176467205625293836702711683317237837096399989825228524972416169623795715455728965293560500699124198326109307530056018907704032625085756018052393687255121749406762210550944577962537722032319073503011640335773493586941774460523659094519542924370784570003208278935891484388158020596661941341410507431573897230406454410660950253790816562516376850663206925605918870810065146738194021666151067687570724633156601133665372125519985168157329189443352950971885751351667162441398507030879723455473121304326815535135773534339316295345929243312180341308596880728680442528505514223322518126795895369687589922103932428095919991108195916405776005348231127364369965769766611763311541264903624980217153771065807823414717862113013776714947688927967025030755726080400079976033952217743605150603364723481078207331338570412174780062163407113935774545634995992057361196951790060926177946444938368046364636356230333804477003058327244606183973392992153508643830617865371289795120390077742428084219439482446714084326061479164688282875701530382536383016710163142662353254402505491819868424362277555854601745879240924195975125412774792198269604806733284468)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1883884275026100034686883339912344142012006,3248592836820578435619356958325,20771366431072646699419799560937286,401546502942901877356261582377342023123463454665493061058937380745,805871731355065905696501499738605096820630,3629308661800823413661178074402373912103126240934211936151,343784933162853018139604756658523209169672007089543464513591655319538884304814,805871731355065916577276796304018126561265,4288364540335078647493602992114,220752966251021403374057644473266947322580653023508368417770024277299732307967]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 35892964134192465523341932119953991468410395572945509393235583864630719113182063947659340013592642270567305685013485286562439844822634224657807297448717498832190505688816909220097786583932850101942086235339489325514497535630031216030627573491261551055258874071892636066131079413105410678403251061167127703644626454054702029041837530060748938316261093928938282611486588678149806902016950763370713175098299460759933619001470518127971650124670764704635629645810673972387255924702004902547651994872018203105689023864319539352078716324914200409323287147456287753948383155822451281139108359805454650348460178243220675767253440677538566984734812226973673654894698498602740865949116951371127004353688669406295446853645593184266678337002025263453083070202735124505432715305277958236289611045105489676821991753119329170866624486874311360818209403842835364833186796360264047665345973770538037597873413447762923433312854782808392248234762627252375977558786784680702901320233810504845463386081423174227763876003377570660472849218163848445453259819802126169662059961324683060861903084870901329636055011258908138828402693325585617541332985466257112037529871643924794130728125700636456649450223780234529662180533490377406582798622176464663603048685075557203428249931042100651633545168523249146309197849282908628240965405703496312667410113281767161783671795977396574389429028294253417913945158165361165500928410769223983386080322219527350111460873127433149300902880889956058980310106214380220744310720277524424631119899471742191080631223811326905036073205039721081475467605110742360098194120599686082719253607248408077285776723257541061701254399453447250838605232031288773854943864865258861017754983980515459655397049039588498165004664183139897928810864309161613090254443282442797548786857232104182797278920398890597114449343531764212929061413909484603300650327370633260143367644330240417182905843898628889430224971216213150860636556616860643776058750102687085584060039665200920014089443692328720040128866830599255790625528300397156529289189316015163314708296282454904401536447572855095405379566484636608780912636793335199299060494747774965676260593797987410874353391337759929016855141718278754118483969729449959398598866496437080880529625220008118523135164173979355920963657239900902256306001591327382332932655453574948911324291088728129986855730913961973947644679425704896330697871007544008125181507829800224714063335788274913542170382046781816271897202141888782752516949752450350630126610032393711267950257297034690339626939689691284599980184962807356169763797795257766784733134807928362343248797338969188495259647119878617736536207105930740917929538161922328651327160450425201683464053523641978620169528976210211054668493134245935081760280129657873410364647392583538993743530298793317611228214823805361126980740761413927975185689165832)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [401532843405483498318442411060581730492643015822753151964712689666,2179001770810855506990093721711,2416693516040925308368581189746,12008424546306496679959912148001138,3109852876785534289533557629299,2535596196067048590888668553590,2535528505667036074293287346553,2535494646445198453875097887102,1709662362672979074566373262137031475618178,295005056259517751550960003,2535562352047579988188252266889,20771009860815870500742707406463377,22717160450616915853605901928554900,309516887957052179474571670,6601723004656875550518257019619559760722846141,2535523666421820624036158661054,1524526820047878189916588846318424259617221,22717170354137377278219939782123975,3629311655687641153426942916148244900464493974239411364296,17525824324228651537602996863787469,17525497508058280197214824762728917,6601723004655252918125002853556881189153563099,5122900029420500264618784888729496036442105187401722257160890835853812,22717170371062338788862342681879030,13827855973867323933631368750449281135471780349,11419157679811013825053400574322008507611374079]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1686454453917369378227616135633771266359537662983832038976671830823759954498465821587153204065259712962699159201055136689342359576269505767071974498811715219685969387981362152441943038953804251333148392745441836771589741678332518182299990047763471102190101584267234269714659564235346606505348818016310327922871093510969242298612662571345552074079631675665748621148083416943932619583250552012107776568480382655845806837661306015024612247254092233352874994375374372809771993899542137005316435968234070333278421184764530263263006812497140734576347382715501405787353056145615258789854569578334735440224827723901784495474350715585909121279887559308230262897594459012941962610461273669348439714574840685320741364880174268889499446438950497120500976333983491352707439965837117785661929984935992513809417485141322209317869328386329254177201076150509304069953220533157421591491198314919280708759974411651968350210553222514742090509565849852839959798022549439488294053281715369726780359854719838505784947141172182285731624986351031001850321837358701052809478828482622128220791357695341826300281366502732852979120378242655601349230076934520067493308561248895536977693562199569679356762586170733789851658237445065646475327361520521153581957485820731199097429814838107125746419554364335467585050282335333899774711770557183976362905414937563767003583306181466865845448206229750453529705928839648163552203637053642387274425737816131200793701570941745022896872328565955354987630264300914807760796420106127082249754203160384105079236050273226834537381827535026024777636215536612167778480310364798861763296765964560516886169995957390799781696406599859614006066482049597757928671246005752700827568815369843113864808693082550241432806227744819917392227019244879471187942768499646367292936460823650760476269617280509397840891836262670128911556628633223610168051991841791330779116458972785305230718377084593416606099520045314532065451083986713141281688054764868172775686099468173362889505833647056189809957306179692159202133817314607865296861319811237046415929142567412648007475186001580168644350822752267732660346276518728350368411986211757036561768361545444722532091792432664139829607813366710813526881514725651606963088750403140328850773266432068129659349593502131928205111138508898469842259370990057794948619028974565189369233472898453011370872257045684540866242532790700187614631554907587070875415147075602508883017908199827177317765074438958556590963089620116418429735016591174188185743788952034783587793182913042920184499890585942249224289132972239074986849266566325054309176195523042577966425867648438721136865355585933735000436641368828938199377232734858860646652797645942176037498648503530326081691723981267682442738107600112010120268848640221356408077636596759510610296201001448601035169785414555433310055648802132273052217932018947268671341854297953000)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [22717170333581948995956502438765072,150214771908633765425237445735232201292,309502720497221039396020953,298640688876356866988991218,265990098719082874792469239,1393951442951841288596971448239113309545272,151133584999095665316750138,1328612575231252395126439704859360745644938,12008424546307824899600606167458706,1203336822446321761716553111654347100316563,1822441188097977388655669175188,168832240053316340906146524083964863381,98372689414322479982574989748135027655,4209121874843481996410426254296,36962566808474307568106131077130919401572574925475492173505512,9817726238707306352873116246893545,1242206245050098465389553543126818803833559348996498413,805871729732344388011881179736093594936313,3451291180570165619925930077306874841704995062043009092655318515344383]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 58883390613536684379312946624307722319245666083467580212786329932177434243851960190140855354408998781486916278098002341606060725130572716444993332034697199799272011428861251355783822453883790793771569867089890226579509399052323519642935683313957770312581441941665003372337071313784591324451812734136290049795061573424939864889024366102110341263464059346261859864050031467475639821521642051978523240691258055541743215334376307273015820159334513440534202187211024293773974496388395656660342074269878702605050746569744865148686061222860264076330285873970980218174910652684582283899247595236320680473281478331607912164123188737199712806592989938310584228702032799171260414457504936589945487408800186908854813986889842265043477720081108944826768210620380252083709137903715556497397788695327750059714398938380102269002818441581190837062596856880778311110789326387026969948890040808001042928711785245108447604526792613111959577944067770979784336363332619047614290696358289911370334943108959549452935550492682977591874487915601788175541960220945832129375114436422630941563209279103515249406278906578179055660508588669120863261645025607600020894662177231870159332202709269902742308996708532231801179349745568422924666256974328543527797155082172003851151059877696362474802709303109682389040313948038085452440564701923041028836576929003689014175217011821345816839961760352425113671535651062235573086239197024578631402460891582169154186775214445394657112297579645172521421904822482820520425665310277343016767817034770339209624905530852163287647251640621503221841281716883142656041055951260379639502276751472508392502807571318897943598798417118170136731197709200057573893993666139818013638431185536872365843237001557431556131957307710114478957156508313332251088317985449228869344054992810557144137559034206523996877910954682442462591108379921650527836964929936623047069758447189425939565458383831692680839156478880788279611829975768822124902709619389747284873373251992641460331111032352760149979473679229091895285745068309766600903490120576538347971593121677858096681028400845645170258665048196467871408606911032227162948233514590299446575483450348790179702074419019582313025777947687849140348640521911484788353848627611783327738474408462557760614831781309338221238682504896393423940513365084858388762561051765547169634289448989630119007915698101524068425575785097594808044201047591402213833981633084340496066583339593894907757311773417986248132977672734748391653744027033566242171411946967082529547196979362526899600911307891596731705439828708902693120361504870899677934936871435555589676227611038279097216298735111210748800980208924405248861054046544738542001559179197978786121661363729796478310545441550624246781310302777310005526081444859566150544085222643054280394883746673643573448817374952351535743762574532842397275065938790838687051971921454836919718051137424)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [6277838095453804608696629464348828758926182320205472621635,309512166311066083760956527,77103094192130148485869076038692791478,98373013883342820802231589321105663342,11419310102380746597667835596037367284458349957,227305210361177682604615094,98373013883342820802231589321105499604,20771604154251719831240162710021590,98373013883346448022610477952861103577,3629314649572897732123829987709656145768847884159663531500,309502719848696093569082862,3387186509157099242964838999535,25439362788615263532986927227953260649807701213220010172308178855740907572422189934079]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 3721315597143461267632549423063505835203277755156549831132850860322936490449451803703029440750029149135436460305736597471246740102788550306412222607516223287285307594140900150457834290873862882548007503189919787970143881718724420353212908478067862167516107497828024058533765493208758373200644227573284751442177787157353169714401523830672996115385715467464590131100451442055829521709011743454544159861495519804742833027409065617388171630347710489230913345795908969557648723154054061986108505561977450698231172871983395156363998275535205807360317081594538658528824623912440855395455921334731094750468681474845335611902360279745158328464481193848834026177217848528850216940382923357584730617723721643785026026930700325386780740067973182119746505972960744734749934204473855740380976026241656167718842523322218851378544667239585784152384428627956032737252292421194149447540394254801736498805474464896339927316993546115750579519325276212189674651067003305427208657854713183060222290166475233325872982962548607913468617170706463968475735822679188731712076860943868068454266498333515746611638802296257817502324027443116016522560782474955407979763056489033381697572380453880050397965190713476072854587181977162404110883345596989502063270598115661168501064731641558609875996051947893578531437887066189743175374656656424303396561737325521236701535926017548971340304134221501608952373480251837336100688848672567916046287118565405230257497585536696433263143241416485500579571601676877425438616912330694570909768328734698028899053569571681693884856166359942799785330655382491367213645572645712289018904358723588692889603626314392586665839170180590349314742825786181393085379832891197532192975848142938463331582608741063558884566891837718698780917596960733091453281149758993300190207696282577620290271663076904832693588293535625462339129048480463019001571792734805453286084106955623764541115653888524784333417802555009691969425493000597596393380043137341810435203573691965448966089222958028473555597509592718923096452246863997284046041120375127781739932514535341473479260330317779071837671047216244974715614237257254761872138854344590653725280426626067420518250371832026729149229338143647127340208234783070719313967136034075589394860147117051465301843423942073743191654207478089641316756498222658870962173113753915187033691954789537980160611408443652629318493811444271899394232104456444394604729054040949057340680195434978593604470349495504868927356872227542674893194681492936674234543501845467289131966068111193070288719303503449605713960853391659269527868478776888065016963702793761062712854267829998868671997745517413000519309184656822863280235048105419814828431915510448629489499198710921395975993559435212571784823764521177596925390574618342092824281737947656357540336313609468509806705387423619261320897764871973848692)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [98373013883346447579528286029858367164,37766967671704653926667550540498963353278848450850994705459045,1465872137000304770502918301594,309517478252853749068031906,5983509189834356355263392222182370261355729948193957767079,98373014081428944009189325995349796780,137392037478635482533587137232419672848993640671149,21252198551937204512687,98373013883353702020250023494791096244,805871729732374098572824118950079032092643,152338674418424285179176934,153098006029362289773001891876872226947936019310574,91353665804515909701809161041312603902704649922545,5395012920553248368207745139480037268817507152755348662271]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 49256837910637055831510635862269047994278497759257096477507167999919995041083610480244111937409899402535720124611149015521007957939249401073437655864226516416477733839982582053822902128552790481566831861207381546896183729256373336431273399168078803035480470875481113591636035995693667206641199405931212340240856587599271604257383656463772058492781848405756595583144691982078800173776687579450435068247357035699408187619882765218941813047333589029349127184697607551076894981239538260174482761291330855433626630805548522250977665256621132724479253663711022939335342005304929874328837084857845389971893757769474603421274374406399377237017021168811893791006088914772861263317264246110146522467591391483781925094140544289731838551502720789323224724419850728284796771893275415787410821056406793964538568201718052782888167039591071461382399670395929130329334972054371376167546735731297711217712386353059417473120723725383334649423918003985539889466785501394018407428081999297586301322017238425570023913166752022071672642499276209341852851252482774218863268743279229736648099351196735389978477285472915969562319923510274390089726386925362620703867440221025707675665032769214746914701028443334060447194805091316885216362634871202379439216731287534511224589048304293065765421921309302920268140461071966987970460835813074044265775230227023786709568333029794364408831496973022525209823127501333509398085676776800244984251162725412610146253616133672439659789088872529186015269986023911137747318497889823690735484253316800960174124780182386456716342948291259386856008074550480910898752802826397630999185562113889232607847268391715658608872188636237785440187992948283495277870188646060095302722293366504118954343768784223868176310141828068644534371894044394223221777869119658279832568615686396279399750721570752082682086428151090319775229638085969456708097132808330024919001968253197520506574995375239773003500971750001974380259464557073998398686053189584808485350015072030069569608945995023789164397841234336856313074674186326471335860026200272924494959609720640216200810684850300233959527632898342144667489523566989560660676585101201069140207930217227843849344550643496278265547706605149498423924582673849846885916634395221443652253801627973991482016188864396307601468215149393471329823529150382349697773024548583476248254991247886456307830965069889891300673742310065582854940274283943114958866603009859169228850202112443372139144338583891106981983901803926257110641865693970653568499993729049844787744905684246533153746224076853625126701312388451310161537920010114312990702985305701071256652317177737998208061807667041445258276457873434687132185943141459611847194985394559786776076387703827938034071012169585783850457630416399296311663208655267390995087744420012098893898911002039882677228061238457498197552137533)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [102315374132093354037651493365879330480247819757613,2535567196015630295672784578686,13203369776757828985668004987708088387172067456,309508623383330812412192900,2139382853850444941251958302853,2416686261009979758746025748642,215210638637967867603478692,12008424546307824845533215746058417,1109322436390870646736185485565,2060125674902756558478847142142,51026413617798895475365489028961453862378479365836414527432964,1465872137000250703112496900439,309502720425236021985831256,10142393341542046552931696724699485,7870377199620383677158686793558366,54081136420951654387779162989071585929680829180302,11330118074434234494714101198767328281712978322,16949372224608876513254797355997950522051422612,268414002007239020250032537,12008375028704482326672179913976278,10883939771114008469069845706198105984385083867,162183340953529428537869565472122759653,54081136420951654387798970029552343874308915653119]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 62474948423228659210873343448394336456065747369069968866405117596747117714622951303908082421346201244917341418761537556640744212077169840786933760217792845192633071152516505813108986035964239109915440423626694064773404132116805896428342929575820327175745408528395752968796771077300630559606203921574839982977019696148230648069844085828563426780332494853300617920072977093636323219873235471191156599159450952856395112677560030352469809060429342851488031407289748714543833699093550808238670687673250424769927739121916315971898230808955154753179739169964983820958370645738997694684569124077364266562910421559389014431230312190349430638284511505103297268818593200648226214367913435517936833532473524762713539084348932845628231498848302277650837077917868109990816919754567135426525018190277958533102425146848535084781617004370428485968095502460854735971618901407916261394085749457835962216007865689079140957564522803938466789517150884039975647694777767604280218278536117666863163710960927636299283756466085428757837228985064750438293756296218852668948510507281240296202136873748050461524363037172019351277751764831497480053444080666554360567313100981400346324194687005927204278590924214182931775192828453249101364612035767579841145105089857305766154439203278567662782769553327204209126131450584190346182665405871692224760110042826493562103997914299066608463551995425578028160446505951816407638394753340160907284368696254533363575538030972908696072371992965270309948036282162020671307860006861443938191674723836972796282758559195410890965871631930886563046265293342875932097480241580140268700475812606180185266183567206399071521293686754709840948873389594668103116521838848374674217321886862631185716659259384951054205469213239974302454323053253563498137272196434977987406274074076922311919899866152873624715669599058094035059049439211861368243836201563961306870654826503021851495346008644493636492400132484822836110758993121987805004497264005412458546826033475653565079212697661834137706721487177424906315248162840097896867282272525606407867882757552550759340870239247943309292733095321827860241574860437217111935946205662131233549516020566517178132959222698780937476216760212169343035422206708999701276889962772752010603816221807949274652935263992194889100370969360381767539925051120796586672013007978010779573172636558000925438076047587159253987672836986845543964359232141203624565423082543334530422709883580536582380889018518502831810588289497794215010373025736919598089665843690777971342731043610400326602872591256573529008221673834088766957103261351104770585033215846651451139316079992311917334703181226660345620089917959470536051004956544466641121948443458722224420786160408282880820645453910624704523973226249091201010367063862437197033755780267383258750557279679642485178688626001373542863211191429106369878778712152575481381283025626433414604)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [261149819711310169112865297,295009778626070998531336797,178938731978900467256552191,229723062540882875628907264,27747218096864454404866,54081270116530493827986760403328022227918361881390,2139353837858517594419646720857,2139339323074836684206376774494,2545383656550953437096528210865,21842746541884273093567,443031572542134584501294665987238491671456367978638282,1176122210326603076462633995150995507014605,871221230303205231212068543628983413795793,805855114057848797835809771155427926371303,12008176954672747588774380344601581,6601565095026998246444607097438763902315686900,54080021258461834573509518165571680278983520087039]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2920138568386473908605989282474729812176575691018666033776196446195819852114125108870833887003381343661014798652786858603955930860327285998483615148376212383240719926631671127181963769588853533702544506867368726820306213990054692083305381649952272476753212609737871942337062015940308414903789201795054584976134179486050247358240919105431057352320863888221431823217389379240008385826865562262519155234929602732119602017076758992270368288929819664790265988027235225588082438420582081415843205454884901653409572215172199098793879497060767357596873830603735531932137420144334430027323911834353792275016645223120752344337390719502230903597284017263139174057662619891274298711224583495114409414335571983736332184451068928383087992725165991737023542933764854551281411427831964640626561151338602091126752765710742447132003674982500130404164587539526444373229673303793616365943070362439086918656453804812308521457184152599654818540215491217173181205768607580338398850021825775011507314942753534468293311371209681282289348530075179971001859137287674388961962363879148503045285113652565882036777653655641195489880591104517404134105576473146855936272166186249578955328656431223451719652541066389528352156342369948513802367339480672820586181812786079747028572437740070905955759755515153518039626291560517584894205138931055504671921757963971798804929866029216332849399530001243380416111963470539887203267538392681329722193959907762283160924893087297216172516777330529034233855751563669198517015599778459273642334704532649198042514375544749525779428896778620022561097392558789637628684175727489021303167349678775904432184388410411682265097696460786467692768127650941890790358232065610010093258077435709689686950351284555604907842625771514288408776621456111425685025190581107085023578571709465844191810973060174245109150217719564953223409397560948238020507169363025761559275617463257573814857696598424365908053912293252912592174677934187083619448204952085275380339527275057318019774657460830850306392093736085664488695396540065955654861291787849201661239127033094514475926258754249264681850973208989496220652906725611575392695151671973020103586337548643141156613253160022291569873805669664754950213891907421613537698991475244157089287377325266306982419688738129785852463701673345296439798484173885937884532522665494277352185480848157243165476564338974983181365455403033541215444014375838037060169108456926558179743659641695926424131450700059869073580681316454359187625773608814685360018119995419412762680501962233346503577459028786849956686341479180577346447228264856256882625359485997671406657668672226585007424695161842974033673839344095945903969119109653130333858818384104354168789132433990086075099969701687330851661593136643682459234917424435697741020285639061884437801781822669661045135440229541988813340093764381404125690327653474060143710368806767527152043836666388984097668816784536020034859649138299236)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2060125674902684342549765582096,297427631382335915475824117,21842746607860339600886,24499870344023634636281,34683842439695704419836,1383063077178964899674691185475488136326653,37045259727567217520127]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2192036872338059753038439239706391855265517460460131992627094125412856311398651615202226362405142048829926001195609043810563624477149574264719420060338495313460778245258096308383259524391825591911969102307968904958901401853499232616723626583741480816095573258473846387810762683821487429026249775808246291930039902615587878771188034656353813500885756090465073867195368115684407276678622267957300461940931687583530891530549791767387384892158375279968858632163212807365217376225137759373673330595126157812523162468461757132544198892765401579536249953723146082344716672110932588224646125528392101558004828437690176279414949260974995650019880132864914246381468201765043625987635568378102722627571301717301430059231621623033828867979875913016575270652853744339394412120816077545414827500974909672127378597385519384139130894584229769083734328047696224705464826487441342681744943364294694206415348187505948273573080743444632938286255829746792343732186491984798014722134260474246636760847897037482310938931436187614319850223741104355430407805419442480554242091023935396926002548078254222115666912657210515642066884715649807629307534232949567827946254496286443171602687335614352714811867540966726361217102130497924238598532590021521046213912365216074882357374773138800318150667803635428648367781542678113338775406861055692231594919244033848863990751456473056803323846429984430154416083823171198719073516912689345179919676982998687932145079834312657925753084275317153191555818310567338336688345444175282286809011240477157832450281433391447170205171013776158866244732802848322497424704736575610988378669319656999220677528936308623744810765167545018419055280058461837705093738960896576718453666675534748690031890949657940676666125367054031154727004252860528929234999341299151390565383519895637635186946399072081016755010809064749102734347363206186867609344003621525196682983484419654580129895311105294590012593679295523847117889783817223737466078791524993021615159259649001398935499599600333857159419726476006395432030906061833779741007523593224821544244429956356615203625107499295591845660863573221510002608348397155951254946125806865348488941925622788415690044985510884816091605308287062880631817669330920417469813220421098478655111378010627990605431361045515138612532112610658806074719428102211369517932485682333011709152747101530633039924235234292027204506302117196728110035649964906350066787653940403559824422864675067611899542745484777036980445996528196916695748213293198678556262605996671787937890532148771128991729070449674745681484556040899590891860760603892792574070702828917976683740786108060069742254566224778100538597834552601794042060581692666917955163349332823257961176037933342090799150947055262454208616393609176792975804379711105968671645466030584661150516509677873490857436296931085137485301921530092559826270252060964049473891795212280174068569803510510310651441108725094)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [20771604178436877699864846056844800,3248636355788757190252242955777,309516887957052173031599623,6601717559474390817610383226019687809546120809,37045259727572588195436,149924512308083390997229264,303472258931080617769594584,1393962748205447869609546339808165514342106,12008454256868767694631227096461026,3110008837365939711448602996453,228508822653772768990359293,454574999821002989960457983,98373257480247707257641357075876835162,2416724942208124127283134230375,443033765909785739776877123839738538211970985000497001,805873725602915764785979718678322896859040,9813133761078995968402087413200419980127399856,15701053228353106025996493950196698533294010302,805873725278189217855335938994921314086867,1197892304819183639098336349597689695334376,24406570328954296543773098416091736522872305402876780375085021282824024063]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2077267234840418525121662029483331731866294993257025729624514676201120185039879366276311580669554001753783102621551274825137807539949122736381283643592651327416621048787218840900641370616261245493871320670029888686927675349487379428988920382476208136280516633089109172405055459587734427249491522926479774759590175576332695674146122413427496978198298020419895751333408866199578352709097229857703973486463624388530223477511384508677757070134201465892517948559475763867924639347356941539170182577655947529210219029213093767755813135871855416423494319546562415065471653435943204910167569417049656003542609661912447588049072741932775970228359514113358771878848082880642236292723685208155484926697364226347179173933676572664372890355689163125991893645386706211194179193742548527220630353872263003723293592770240947438926271899203467050266551794249579849116711993076133317157005234995692392177152079381314372362559376942664212650810991206788244729585415290192697560565494003063942231496116817357587493938518539233615808820419759824601365352489495802039731401555797170540538527034802718971051401572373726147026490733489375568681024559355986333541322875597057605024923370129591182276162126310576769612976739080261828473831286244012876387864130837829606772516180332319260428738340848864584746801649085365563565713913511477213226202394883775095867701292645447177246407541783496058021444231616411547816366984016130692956611702705926101457354845736253854680634727344536476934127014714731490618416920651250176179693684487136867492708061123057762209489497127630252749074384302618760805576177128431517631412464541624637814927374424581411318721934011061022964747492829878033703085220652910893451776832599596362787666227080530874904417259124451260877217807388144116021986371363240240069556430850113476854144469286159399914704477687676313319434895003840793233182253083313104376206816465779982078994886755840562854156754548027844213818916520158914550462659965671155886828554524445968546950835935647543798751283287671662838446436050749187473280918431864151326617582568693136141678434374894518473562578268671222642056613955542957803101577172152366020737731832846382551715222083087547566623738992003658872524754394024559191900169515152894070529624985531356832913976646817240895529978376698770306780155171024535731262827676569698688064011033204708758471751889621371729359345286026988309835139976821978559422869010172226983776465934117315695558014807646762024013543932030584631702274396963760507128057732478296565228836701620967749068268992835730399570800637637818817478710008334390049361623060042551135134590939339877112204420992995503233093656570946799707715649793852105092760584308593349237542759896268296846650510644284542282417842647868297013797571251000283807025784979992932572156973324321864991312724905564689344619219587052305585954119591590331354386511493414337599606412898977019412105)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [269610677027052084219637986,12008454282256800202348798470943015,193449974245240891696247081,15700530493489133128751407527541027253485629752,22717259485820206041781312068153784,12008454287092503480807315169767928,10973295243611187886778259069835200878183477759]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 28807133058998364084980858653041301064844738471319027245804998403228393414134216269808337664676403998236021275486325321528244272252006388719632185627107806898639463517020179539986980087839918996687609851938202370041465981061366287485105444872067018450852337112033886708501664025151199021630604793986859881914397785299109335674719922803564289885707161388684140202256611067900727761012376422662176479706559917781913955929733562155107014847109476497367329461520338173301640951742027869506028216702434437502750644504605444623948039469303492152890553312164086542708354741336964331208839289032405616098981985789209936578080390541760364089013958297293502393109512195519720343199335283701855891408204527214785120885368304391670166393970776748071870690007836581259736143107991147117913774855195796545129072667370506286925143951977818778692320403170047656222382258349156748463489280539347074017312143547745035405284361104040622502088245305679755725146169467632620518347560379976325146446333138589545635294344962519590834825234197052712283490226112032529172896259127258648710219938709640138450841392292915383086705892812067809897749871080583796255811383771896158728201124609651708350545686485146374849301735297142442481259354269118814552864026365594152344734624631075731685156290751904382649797894191737627537522745660773092329444701980748431187170227661911453015730876913879530888156422671726095024367748688245584670803821465781269738728628616976714246829792343297590794097614706822813566051337560660092141543891868716715320542196746670063496413995825924225803818867508411541164435101086953544938799497068762414874625067060351371497381927024758869890407638057848375409044370663211325095268121040845832020676452771846732224475826876782504199025211122251370022857232767351407495229038170246104670602102276170958937343510599148191918728860310018323019450959615187349726060869012383941009787615850941918545520131342142352490158292403983396711459259970446726858785140164649475415815807502694009831135355107222251729739603466574621267187954277281675803720948111924298087185480150258145710721463511610893694761286151085074813754047488573387463961591038526136007357579751697226331785795545516243722313406225656899992224750721102108001723430339966115312562646401008438162452343919657904456173395722194067750293696165346314168511494520627164173290650219764672652994153529150952490064905103045185309124901150845144767063027389205754914583262647996276676611804475677304406413342648822929448536968641890495349908635224567556158145520429429528785605339381388032658089183592643618287109495899644579879110848095321964130964173764137459004861827095077519490867003998304066930768542119371289681464449523120394012007466776025930021259718122468805245207747282230866055441705721906298943153770596)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [297427629760905881284538883,1465866092371386861136301191698,309521021252756572597809719,10385554468565230546141713280201514,664853349614440075012747605912832380674558947423818718539702235965,6601717559474390817611593185289342518962320289,309503311153413934614475686,1465875763777709518413792441298,1465875763777709529408908719072,303475211130717153138996195,1465872137000466900081718490092,16770966263020631518199646711388332304803197935,268412524105972108208534512,18011631508169524017221887180174326,1465872137000250709707418661883,65891718087682564940568063098500811244985604125210274511516671]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1507548395586913628365505460120292318172685549341947010495454754891032039723601516802692123106028140011850098510308505507014911030402768147242158804805975004769302324514358110241525097853676043038068460132205085271190360934298674493192800340342257294447153917920549799654160395699114932717392202052850761452232756003290482767712261886110214384550082845879869545667976628412869219012742074025281110575925754828282222122441426528303417352522646738049263405906510160180032943482567914894202935184586257168257804707346080699102419359926167731442748086285350895554778609632899928297155353999226494460254103231831421716900011590111501241448836077316296283060837296594164210903946663287824145549494485024816792551886293284504365986137907616132703370366004013394572922269208567767655521317214887258395417561987482514274598117739584626845609656043415308694012510102236589903173116480922839352975386084208058237230255402672353463466346265376720807945205264179597913534243114369481674391917454859391267012848189553179035704631666434811037214326778774748043121209968007239146828844598534553320158537251459608526233606880443418676767934089637403313216910247479814619344223591315462228029745521563705725956870223413787399256798121210613137928532464542027744466198948688707805353643321978366052246597929019573184449071600105508193644394796028058282621723922905254084113255298001029404694724518907230578058910450020947350559263161055089358472024758191420407961147342682398097013541799654991785148987725871869412784884006507982167988403777710285136202965949286678393015029100487931734695459383846604374573618767581783028765061123871331019764119750385820584149270438293237397804163409585548232437284188689350054956879494796056069915808674638363216712949398274754384836146497371121755527193252622065740510283972885178957449969550056197460078403009187483420519239291340648948329897116012059934341143157127105062079580717636215621578005690014717605212693395478207493880617627917616259238520533447012326338039872760165840830092806098632124114761271326771448203671722267167059828740767787857394309342514197628307114338016830051022445936332203085088524563172951063977859654712307160666118996133181310989368052143837160179227063013173362430507990018156587757153503911146454828012726790504496789946512329235351901698830511410111194238018056348778010288103521990924645008458398430531080135716164473113658639353847468761004174552674722407629630747117802885359451536076190084665446429163882528640099468865281127011025579369683550003543412859641985222623364948433571212479903459730764785515428491029439492313112217800093235374352549855745250394381663447989552236013069725557629646068000226461940474838685040056957516718813203047148551248983914046955203487023233233769213123198792365091233132496294927221243491397257881885177425350676691129196732149744384)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [10061065631511932882575346365264951,2416720115654430724926177440867,166168753311007358243565759560123053247,178939912570521180372890890,1465870931025910120485640631566,1465870931026126337248219526416,24989077512599129068293972283946257,23041778061239888141703923253277970,295005646555451254485185811,295005056259649692946298132,3109815400085126236027799663902,1465870931025910120487252030753,149924512236091770878457122,2416724951358573900961757820195,1465870931025910120479198049679,17524952739485232270257452082820511,1465875767319772663717930890689,12008454285883577895432639954580972,12008454285886529428556227051681278,294999743164878957898790399]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 2705054949250364985457824911475159090030926691399669590097531647419606830960064694009341543113425426516458514926779130994422488418945971943871637109645230219572343876175299827323954656910928111774573398668719355695999330150260059755388938060395349233978651843665238134050741649744421492713867510867600469503413448901353317586328885368727642897687469260652785361320914548245506704671931492470089627356127410649473693614080376659778981870675097712786445286072237378449688891000164664116018249435718421367271508343458790122938866231697996550812659608766603554847930491699822401377454912695643134267189669575588779558904424746287287184799785260443731632025781733638610166789828668712654246715272824117473529561762896643652197842710778337987314656095961472047631032281367858117190164612019602712963535635176960692673981014467527794625645804834808196384166598457661366073506495577985895575017635843790298444418909801279694103476833772191820359974617077061489475572055604423556599530176803803702444130294811332491541302322970924458229709906587328636503855201520280635018085274064400964368929769047274397116932094609779683349589544696811118005392363626530485971174224956339381025113566189130364058756185825193981175883339285065639993251942371834807457069437684887381680637018771043921442099296497793937646065078615860162817303479590587360483660034116236797508653894181028968451051287284058090279322526118925651826768704990067973415904641549881380270105172614169746134502585303584742815234162263734095166763139176286026548800027584666698738717162928275978102515276688882996242593032666592062943227435828129026453458779130029785222010100483926487165120482361692407706296991823407057314354158349405937135907792629431519332508690353436269157729265896191293200028696143897690702278793799970733724140306651054294756999742980655473626248837150567870216416871862068531894266344358700692939569105281888000864664737388188701666642702568611595521209091266316166929603922202024789498933427600545095457694336738569889266870300306320707076166485612806879779554518513851502133707054000711080730230533429467049037487254514303036041319186786446472720731331581602052023920771954145685154594044844369929296245158464722123354987863463058118558494392147609499178762901479271911117376752990702256655733962093169103782631424143362067885441110508307806917631211058185698583366565148146577559311987640192528306658623108858006803442186256539547992439401289923793850879455256101312763766483029834473290316836585772164816048130418507597469847974374106501134828259691498274900058209274500375708826244746048498862888562101005615840741566196801453942701676542266623390671132390360431218306501919260537988494315666715168077468509372511576694088078760553513244704394768520770416566774565080971763660282714684567781611601634672943182359915457903552827611066883168055164129038766232565359042160012651945972483161940992805001598561393272086363903674)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [2278050277597938028090687387196,21843251046206198412879,309521021180690181391152721,37929172166451117061714,19797929568815675978467598554003059,146227087713294209398502133796128454353,12008414642785739260684792104941273,162183665472081878038668590431159088866,12982207988250333643968252195796767,178935780211550120339339208,1465841913264464463249527306197,2485962537764596445046858086363,178938731978900459740231653,1465866092371152566191727245301,178935780211574309595150332,1361292982525046162558602658691507015022591]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 12881813928982548217661300078531657018045587239857640240146645057816359774707936946277103057500310642061161846714737532608787510824621564361440047803415622637792751421556327763496773846117147181443164645401601273704425429971439562879486207055208117458327832310036085122265677099216926565479092285822148305754153763670575411940962005633639841444646720028640488639805693244051764185787144657901094906885363007311304261405536252727395446053113486989680266086200188235904350400925206653109990333034301468971479526103159023922591228211122747675617274848522477173279613066915718777377605564735660211789445727181326054365810885455697267584335069433796743510391094402755546530303857017602125147738443091966046709838715931381623056384684404533275304045229683462845849854401912627718411780629788922501356513670932372692831734794056214135942640980762537164179392089238807068250952548028842581806156435436863820919609128488571654519555164191837099081832050281891153952204677527661262375831247715829772358758062961132074042477706081519505931938456098693065762996567459279584786870346729314947203102677951792720842009690113677179541229048094679536138825894190341608950179012750266403878645389529354192832169481607991487637820130197342722009780096640466802533324112961156236407547630163376881113211459129912237204059271898617610287702576054925601398941326258126727284010224381359024971444585110136860152825633222247860602013169935586883065734155372577966426018272106206784171353481876212820488959703502360230847118843972554828876538635169275863283304417516462424254051504690158276746765562020789395143921169447564635508783108741057871396014257245106610437404262255606578682885678740042209675699637549176846386987661922201871803078814237691655638590429576864107026092168760589135814794160973925743428289784707014690175156611545333821706900768382557553408539191765493397809291241085470770792885189460343520257928977341447131385706455345609293913111092965635230590311334114219003158747671425796795000486071569813006424377689072689490149985025279528615526390410327772645931126296373440958645097165110840687202440477105852429244283154027844040888339633746915646656064391895276878336740957999616017155603840959628351913433462423385510025790329063254434283693806249781608145487752455442664874883937427802634080690870656873819609588576385931001818638645451525101964586977822497876172128394911280521528089899802187924861191812584618439924655201565028714555040696187740819399336445727896830039717803323956111824535562686735583107379919698837418853332229614579850056650554316795141486977532220928839130949845529266313586979166261221307904113371797945685432700205396770111953884135482511750325837915314858779694789850869090329870976401295082359885221306025165704462909936658408319212620833432706143601075252352547770462105207768479430190365231956113874123085330597815532968324020422661115176)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [21842746607852823279672,162177823860788441271955237883861563450,1524563374791416984579700529360189925259468,1465866092371152585984010287574,12008414666966617250574167811979762,2416720115655295442445059127795,3289496939346710718998086565976131654035201824554357341133182354651647]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 821915958649996863032374017676506682005298529858744750087832427473645372394225171824729035327307355050162354919898775095843494515429611896611778151522952267267138560868785052712619340898139330605637943223747985172173368469432416795160210777152669154512755088948463668446922433051734590118256438587658981889694572230768566113574373837475416787800994797891787313852395407140758360199995856095355440492086053707094435315161729741571945388410007583343734461518610233619783954833674931582907777328488062548935077529993897349858080719193891959151140939589690673386649706407548431677544487025819416488790728839245180926434894958113531259437973010881706654808300300662996714373988962317152955085634598258920088286302306547163985785168776638681021444058974263707081786419390826591471143170269793953296504654339330106413511361827534002730289335556206624306024490748415181949689853255502659007715466623943276589567525445380379316997253239927785885690319856196851245699632670769025997940505099702674778041264375589660834817917513820047542381980581338003186717134524403155436680448827365646201977842045994031321333763854608463144314225277292877358222059230279953349265234024539455467368294954384009588425368681306523218709239222339843259976607733088263236078501518402319569695887825001687286365216505400554296975056326774212211405632352315512766777643327687231589080708115408071778028353013500008942719219463235710017801590028844334776071632685159113005327049446703204959874767904919810537169531696905354527672056529219278232165832639691664059423146879744919514141093272956288096208885310339914544818160573456918666464586825268364279993315089063970581547286091212741613342574318630943111591295201785678490027616511360451647684088233337883425062495270475053001318852977866568353297543882648857189067369369567231045575263901826954796420026063547413901489889027583459118712331284065868973480239775314129944752334976345267376665719846787820062593724594117166446744889212246766144813844373007289960620120494828364855237142823365544865508962049475057179622449039222943172570139889514435885922491070076539814867171591626635912584320398096675138262275504544217680619652551290167388975416588830952297541215041724265559945072062509438899804561906947191136599562657044186729792944678166249200179548313483314711845946344223903483226047460761028215378173445400521101715818925228550752068770314885498025589620893042676867701773473418502403685807838616044298373560579069298004076238802563326438128326615440024725682578972187709915192483138892592399751823295239559872229070969418371356627380762148038593725841837536935767834340573831506709590864885608256764224795637164007844098538733244162000136041398095821237844059178309806733517263791094927544534096663672150493611408553427444)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [21843106931018122558199,21842836715040480328442,178939322274710820861934436,1465864883445332971354835581834,214001712818397219162323863,1862040754865423483568621812684,69507034451121179188150857745414190996553750229387844269210578,6277544769517787460389898927607786437439747328728261131249,1206066552117643658535828411719250650928257302057016027021231394569070870756363021694240914431]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 71357772109099470419065854737949492870619164671790328743604694512041931389796760456552665468388991881344973680912780985969157558465028278475636770364660221479746524520908756149360980855092959201850359579141105924021528901724722069584532106839095178572276545700833316787150407226843967305471319154234744024522222077505168228566451663527361453379564866007625830641929806837948821824712686773189734574822100755281835364229328591529601491086703139380618969488709668894969178555358677685098311431886202263055384108286076124178841913264298086312303960878397769352318475701348720835890357716827803693459196036714385228157038029417651532749953211452805731579648936080812474434671840247719674690802340122999508530013694122278872066295107443774057001917363948250235403861868910190342172115435259451383741981961938806955320242777887013172338483043692974145512822699844177039099409048667904345215514060101829050349561277467173319234278374556934362758942372001019534764749795618390898135822248933118476993420475460474588252926363303273319723952980132204473791379672147037225346602038945569643731998019043598344966218206083057892316612645014668792814224553379490337637009011534149003272694489086210294034668056131639177363149246945839157263222009611281669972765714822911415498574036913046738432602910001849604442735741980579205227550642559312213715038629837676519023425968644046743318333682469016743006312781394340885287227716756424156512106066218291202814111486690522845582398208001041879152478773632777094813946929130793499228205454936397236323266929932781702807786865264231021233232749660168920007717237635760616843786092189061176528420904927162257202718190072720669189797870164011854085069926947357013069553697994441527631083832134889160264145430087632845710150873619673414283042712728065995675707154499737856200641094168398210907495695385657548476810604285792677830454778545438087176650006525122845482833229271928566463432875172404045816880774878464808613049431996904003230611067622929660213598768215688981494575587613616441681221837864456573264953080962509333955276766061744127981058478072110654155032886057316472001121271815049454237108270173384123145947177470375097485219641919565732191679544391673973294741516846476779358103479486922538776312887099827620314517424249006466531869130738996499244260769018924863193596924569340876800532668024009331277405901063359107133189129482573639124066656513576858656097048272436177392808867966341193605292036114660937767183496753645490150697639641904823185954382240200001478091170829015942465060335296243531444062797368751319592554080657059013722627279185296523346648667977616952969844062369286316306526314324327677539959392954534131931680371481111139553593434426828514330768678143941609064242773720098041258958092271105599923354471225805)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [2666350904278940809]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 138 s54 31744 (Replay.Compact.unpack 138 31744 18448246211252423153162360999743723398461541592699894898593009191621120714823538014158254578563125495650536276519154278394337767699945885778538581645486164199815677624503206627815489891148645228190471022807442798639476355078322274286029369006246289814909486472869734657723513964676297891159042115822075430513199415221557281538533547533570057551670703489893818903505645595147160714590066401087970229722400151852556292004294928436256353871594460360394078937804356468613480943256771881892546962213249335953078263744782041796576313489681354755091496651343843216543597058693000187880046214033254306602759915556440402788260440444986120723482310743478646685342474647884913693452140067995042037225096942743908148045688285976944387452)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert033455.Roots f) : Sat f 356811923176491237934514533705626939780235264 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 31881
  rw [show get s55 31881 = 356811923176491237934514533705626939780235264 by decide +kernel] at h
  exact h
end Packed033455
open Q7.Orbit033455
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed033455.last (assign z) (Cert033455.linkRoots (h.model cut))
  have bit0 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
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
  have bit3 : assign z 42 = false := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have choices : ∀ i : Nat, (356811923176491237934514533705626939780235264 : Nat).testBit i → i=44 ∨ i=84 ∨ i=100 ∨ i=148 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (356811923176491237934514533705626939780235264 : Nat) < 2^k := lt_of_lt_of_le (show (356811923176491237934514533705626939780235264 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (356811923176491237934514533705626939780235264 : Nat).testBit i.val → i.val=44 ∨ i.val=84 ∨ i.val=100 ∨ i.val=148 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3] at ok
