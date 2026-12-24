import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,43759341572,43759800325,52349734918,52350259207,28589718409225,46181904453642,81366276542475,151735020720140,46182978195469,151736094461966,81369497767951,151738241945616,310099059052561,362875617185810,433244361363475,433245435105300,433251877556245,42685992983,72572331266073,72572331135002,107756703223835,107760998453276,318896225947677,354081671909406,389266043998239,459634788175904,354081671778337,389266043867170,459634788044835,389270339096612,459639083274277,459643378241574,50583172648999,59379802542120,340889143185449,464034445496362,72576089821227,72576089690156,138547324489773,208916068667438,68176969437231,138546787487792,138546787356721,208915531534386,208924121731123,354085430464564,354085430333493,420056665133110,490425409310775,349686310080568,420056128131129,490424872308794,420056128000059,490424872177724,490433462374461,85771840229438,94567933251647,217713235562560,94568470122561,217713772433474,217714846175299,367281180872772,376077273894981,376077810765894,499224186818631,217721826545736,164945805283401,217722363416650,217723437158475,437658516033612,446454609055821,499231167189070,446455145926735,464047331971152,499231704059985,464048405712978,34094813267,3624840776211057328787723587668,64700518486,68458942551,68458745944,68458614873,307102580146612414585442394,248518888951899,565213677391964,530028230643805,565213677260894,565213675425887,31947657312,33021399137,31410196578,31409672291,31408623716,33021464677,31946543206,31945494631,33020285032,33019236457,26577834090,26576785515,22281818220,3664450022650534889795930886253,66311589998,67385331823,65773604976,65772556401,67385397362,66311000179,66310475892,66309427317,67384742006,67384217719,67383169144,60941766777,60940718202,56645750907,302267762492004626020765820,274910391472253,266113222611070,274909315633279,556419732115584,547622564827265,547622564302978,547622563254403,556418657849476,556418657325189,556418656276614,538822176313479,538822175264904,538817880297609,279308438048906,266113761120395,266113760596108,266113759547533,279307900129422,261711419117711,261707123101840,560817778692241,547623101763730,547623101239443,547623100190868,560817240772757,560817239724182,543220759761047,543220758712472,543216463745177,279309511921818,274910928015515,274910927491228,274910926442653,279308972953758,270508586012831,270508584964256,270504289996961,560818852565154,556420268658851,556420268134564,556420267085989,560818314645670,560818313597095,552017926656168,552017925607593,552013630640298,283708093337771,279301456892076,565217435947181,565217435816110,565217435029679,565217433981104,560810797535409,297428516916237805762154677,3723878398533872686337485443255,25962752060549764298616001279201464,212697006996089609019136858876800635070,4864100920265314500,3723878398533530390769667051718,2466273990019768175309298045133,3169281252668908119269103407311,2416735833167915194939288752336,2268172147529357645749133676760,2436538037502888989452999004377,2436538037502888989459441750234,37931045989389130797276,37931045989392083587294,3169281252668872081673844396256,4125765703509086433,114634297570,85080409278156757989700030698426601704,37930991605309290483948,105504411885,108812621969224267347792117,4486062474085011708,112483799293,82955899134,3060318349957280364976253833473,111413072130,101210034435,17525982839803295234776373718946061,101210689807,272040779628483008852365586,112486027539,101211738388,272040779520339435672375573,157531368130639655238700917062892032315,2535573241236087290407286214973,113021456702,4169522296563682141103287046463,101210296640,3060334074553449714211733901633,538817877643586,309521760131528172886528323,4576185047929950536,4053716909857444169,162184071833435024332689505084498415947,33208048925561006494031,2466248599036051936418873250129,2535534550739270582694312939859,110874038612,83493556565,642530209001119204771914347996288599593303,17850689579685340734234231695118686,2535534550886808491091391189344,17850689579685340734234231695118695,116241764712,111946928489,170159439808151774010690125876238782831,3458898668467163504,309521760131528172617109874,2505891698054791865644159373683,24339961183164980744262579382522229,38075268793209763008887,3495149591802810745,319167042423459685991584122,319167042423477280056840571,29517529023204852633980,29517817253581004345725,30108185121534821667198,593744332591490,42417525126,336089347386791491111817607,336094069753274360757031304,31583672463447323906441,31584104822205691007370,340925640961069163683058059,340930363831959589640278412,27451601799733551108493,32173968282603196322190,32174472690159508328847,43388579617984232886673,43388579648770558464403,4143681137921823125,4143711924247400855,43978947525520468808089,4215747529126515099,4215778315720823197,367529978598566580353241502,35420937548335619248543,35421207775309451497888,120960507810209,129756600832418,116561923903907,116561923379620,129757137703333,120959970415014,129756063437223,129756062912936,402469848453545,411265941475754,398071264547243,398071264022956,411266478346669,402469311058350,402469310534063,411265404080560,411265403556273,384457006108538434353041842,384457006090513040727282099,37487243142355005411764,37487243142353931669941,37487225116960305910198,48110946171231213261240,48110946202017538838970,3855521139105272252,4143751515256983998,4143782301851161024,4143782301582561730,48701314047981123604932,48701314078767449182662,4215817906461675976,4215848692787253706,406215605132538870822867403,406215605402765843581374924,35421784306439090868685,35421514079465256784334,200134472864207,191337305575888,191337304003025,200133398598098,472847183614419,481643276636628,468448599708117,468448598135254,481643813507543,472846646219224,472846644646361,481642739241434,481642737668571,423142632912737698654917084,423142632894712303955415517,37487819673484644782558,33060583070399651058143,37487819673484642947552,37487819673483569205729,37487801648089943445986,235322065654243,508035851194852,516831944217061,503637266764262,503637265715687,508035313275368,508035312226793,516831406297578,230925093933547,230925093016044,230925091967469,226525972763118,226525971714543,226518455521776,512434433659377,512434432610802,508035313406451,508035312357876,543220758188533,508027796165110,239722260697591,239722259911160,235322064867833,235315622416890,521231601340923,521231600554492,521231599505917,516831406559742,516831405511167]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 141687912365083748278375191509197511816382035017989463135106421957091464054190493986771803354589519845506386648183783440325128730782815443279427069661309625394641520445042675370339420647607865318682385549799782262617043165871953640472653459911501757780747303339251210237836775133691613356913310641573256435682708021684741010636212745879128114182786121663663461371747617469025194349181781201481459533783296506949525258587088054547628865830693222349881975174507549121316068373734379719249751943242831108448111378185674091196437276016436173519392712729275021174102583696523334565822323913164094660761340901693127804282348135865999604828860076713714840306090013494737008290987549043079252491986986837765005007977075213014581359259203408112820594437082599628070492530652240829483597373484328368901930320572326808047802494609974142077980048280130161611091444273600353182534054346617270113056845255904981087876167123644327443701253932669492496420941387264441028495091103808700388588945177572594454103199888704738920526154468586560077551908058058667341695112643135418684193110404555590066304918939692300548904139959036714535603545731242751522307833219380493110197197924608409483222407553386320404652046022953656106199928387397272147156613515422207348273420161358516522593955629826400666273757375197171153158318488429234594593215817844005607233288690063097079008653122034603874399193868825645621022204675733947269371542754703107450572466111055698107307330050825178937238533867541524154134370694279802597947103499944765075970278176844419236458827485768485601916903784147613384614904522156765055187128901626701097642272055201474287736594695618531740140804958061129347547858263667000879387930225796024101999633169682525876100386421740560844550795068314667757967157296395865961197437622367708961189029446981057417395277885099911044631256400570645222951059538020983614034771900352596269008465741650174542926651991403167187941432741565040463750812854447690690536215706417660991081526932398559509834107988860166261330186368502624861922842179989632828361275108239955143620099568614940435766742662520431137657856885622836205014833693953744496597525705192006593929276084108350382399284992661053302281369272476004708556268530180822674828885722254181770220228780230699278530481666157405080242360656437250542620687331611170030401724058902906564057579430124624807620057214960766009387143684174683758402686913940856449167921455856898108557258897267248735488592985336028043564797486859834736358179628084172539096218423300807053427468569776750549695326393765845766529706009230704929971572941484451125477531376165305382925791913111547227627997038111126354807527922257733764117244660479821320645291667325628059419085711546589211530025157838179023783537591060075639782018238618177494030946039618368442856161794956654970362331903082313507174304315636069896589227723232112531042471941511415648801629436218215197402375663706364818371823694326123093722075964169802456271000911122317084419512970321014856749772041944087641784242299847603358014276120624939505006543397521851955388116581104311714260228620202766126797172044504657857734598409498650154968810454004703047998271281385016936260007290798561350467486866743584418035065929362854825397280408426414073118880433346874457261078098063548643230052712493213339813213760492231618061832812116107946788067559952311954896175595377925692963667522852837125086790584601569599261634839475909159240347131816286816483842177329671585167994177842107359421669387625416701191400155700385936631800638207770496761413789962475209930954375072415137364974073584402305245957169463211469669516246347359327930682663050691436698947320673671398266688713845934342981468756637661467684866488057740328656880344666109908977407930274058050017210451253914167806324153746033357025744861783374433869619795296074747555627917839335251393847052068295788386112483990937167303451601836787792292453497090856414445030878590561505889795419473482824810348474890437770971176436274892378302692202867735884837082917367348764530347203229377662468053930958978742480940094490312070557640487533505289144060055113951836458024463611285062458650020523416899979415111225004202626889403072514)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [516824963060224,54014336708352823988738,4576185049811194372,4630256802035929674,393640733708876,115168154189,2139398569886190144186501730894,494823455625808,2505856635515989549761054511698,13738484205045382441132685526239014983750816343,272040334474329554904846937,305895130336728668459373147,2139420334093258523610739642972,87049890856572108216078945,4576185048468918883,261159709220025824889737835,2476175089826333368704367661677,19473411088914122261849733057352304,309521760131556759919956597,110875218561,93158019714,79794122149425116526809736,93156446869,3179141250915274771734955692696,4053716875230843574,111409926850,15543226257736344451630950250780682660655173904034191186081512697005547549592023274282,780530184021329482938261843940743388801052210628624796454014044350754414414675555559330541615829098665946239582702619667209748732226477058298879]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 112693067546093689443877737866434623042216601731630613179839659570430893069894426201201680568425487225535725030520524084473302890763777947572382282474709849631709181366873163661611341666979829402107533164084896477345676950743378526020187512269971195925266157463396913645958359421693068195685902574743716500745513758055790523913431087465753620157587724544061604504906204404004030796450489208089400141470865249693211494225893860861555392557401420707105151782909540783782086034678641002805416668533634839270799453086454575528619287593825430554764514406482320990679346657784518690130770399967514830188311205956306406967722058727636786901589017924188597546954084447444471808139347868278869541916011249284071239616166414187318330115758913157713791732445023091501106367270946587687461985717672540596773967761478584879652954245841660282021063967129686595975005939464475134490958321103097305059773973785491984116566285629468961984478543570168191982429960924195009433048998794258942612454105929801121587105248438728152903033530422483949399897086791922259962656078319974162162498835375055247657009800178530878317679836287045622059087184841767735884938789679291309309893728058952090981820711344082000199276426600012540974629456078903809477601357258870169149372030945263065036464237567316707558704976004084529419848453862611664806999732604070928457540273642520523940394196968918261144733382886791929663152034108642867623555018519603910684239796682960919201794266402288013558045491097494935778877179986789122699798876773489401334274953763134706318029939544924408203163570153701377850390817877296018000840464364540988970158509550337766672026063678493927313061319730366505074080045045654073578531134101611557372774311211873697654866810712824572548633921801492282774873462333097400889916006234761039000048881622978962785904734139738895597438722395591728031135033227972376802908001619386988811343930030122722295475618315760036007443664404277404692645714496527007743220044189907467454819461551486742738625403097933770640127281919903467156636512441848267814340723165955645219001686618806720783521795613848206359912842136229741845879547019277954832940439663026939803078274984623392626191163332227626368796551869535898747619945641776834838586406964843939337355082166445437352954551300980190925508322291814532229836623870204773179217060247173481736251849296311072273423984533542531659062847811802729797067237610262389811660188648119955750933143891815543149540097005243061485583674413220557237926067154718074756710570482037955200735436894020775849080064494165654735014412768707081187993536727018915169074207003600660896912592494548305275554964170729389456987108179257599007862987264127892578252745358529763556484204959496442294234754488709308347997151010382678091234673001273134780415278316484135554601677415968324738403038220071803083407590556442936225535186234637237221664600539913083686887894949110)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [61873318955380588727822126360761867177047803459673159503582260,59622146906760527680565,112486945846,301058836456215016514524216,3477168184817030209,2535598631629958419789272519747,766334374619857396696487115732260316831201574123607143,494832045823081,309518217924313865796752532,259947093583189105867461824,2436538037502888996056511518020,2228549598922160290212132721992,3733733552221550857218265716145,18256347643848240429238108233307572,111950075317,102286267830,3733781919438559667069225145783,696981374102832885625458049498727904449976,2535591376451691220324127315387,297423793973217213431911868,31437053366340579104189,57555030535047049516478,301050571432061097470531008,85639796162,37488270057640664667588,110875088325,7552847485425101651941151010999252024572689463156914394568,162184071833442268736869210795002205642,24989731275512714830728440623568334,61873220875667435035972000870415651025987270334977034289059314,49418249406482010114061125857256496793493222661813667321091583]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3145400917259525682092287719291604800535112403326430299358565324738790891857268070626235623528317293111012091220545899915107276965679266680818018713199968530090713786511659260706783119614876965624459393882272807111710082431130419808832862301847100668783668092425254418862312430373441039300386452161066335720429627494038247777989190801028981523938348107199007772763331862042046485493016882805325014670826855013237806992898793055232827516319526202610318943058677477103355738299736383764374927042228636020576430958719330271234441025226770902898539212193707861294118849788276887337340884238304617574312970901910674233633426496881228289263744601475648682157869039331220160133836151347049855870532563416926272933042592999708708284958742407225469411390728532994406419697941734120754355265915647254828931200296165272204963313632941082946270793147517632558696812595693801223668562449236079770247407392913892739874861712197233025271916280174147996115479262227606815972139019188996845421629847902356019579053289618264187087949947488725012403157181830631371616408248095150901385485182141109111216628551365805283497468467532286944193026389041510458532337703800211948484893862397978777163381349700187278905746304046489489331615446407734631021033393904923764195366883233100998969028187780656694439464847448206853032915652036545093847420057248012001151166544901451674049896391203329453552616386789871535344901267067902992721476066198806125489851016781433309428628473483599419500569718951083426805412588027203500399579382819022622789020300123632881708428988727142400487599324846566849761946865042939764061529944012476484243418528082147431677168911305887787230196023680677446416965003909078849674455740045145531008497998461567293763736439322131680257850465209633265273931914540921751254565392978806033973393224829069524024437792025227188096651907564836213852343270250162639994892075931352612348583702007591795663556839550779311311755453465798686667420076973211075526885889974093808407781719987241595386829320495655247196335273019802948288239537230928257323687657958439899000385390846952607427341755835802869624925948796841703775932674909132024460491483560370182252199974980135813792148920965788217392760204405033413216916983005497815694905920194918259902170371195265333095747878546408830923239158246563360582840774166488998212526083735632010401209416985685516817588150386468444939116810828385220377987595971517441884579736980176266071792993906016898643422690027752126452623381168669606273618268375585855380690805566107887423903235422732133295957872208516607113481223764597851208716916193784644887206335174610016997084521853019839908098378613004463471520788991068489057428212330024002939584849432564814444947980771047390168984905647310184411480298800878813914046619437770493767093161964181168400718176461463533174671945535720735363244630101126206431107049044564973350594739140063662620716375937273001)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [110339462667,276875449492844469414925923,3169357424292756897252252849764,297423793883118828311484032,18256347681333354156123599628342917,2466273990020200852962547636057,20771653708129330931176323456079706,111410911067,3119751561396466806824578520925,696981374102832885625458265680306111256415,59768639823892195710817,309522645683396048804878184,2139420335421424096917827753837,7552847486886826688750594874520720751791164070851450411006,3044780834851952639]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3758165615964768105124164114128984766413227798970489631644248541767066118258537726818081266381312689190395513246554311176047278252249894832508011310912409136111069004285854798864590004734168382257274570185221675967878120451127029738199221962805957701195183168299318234508540293212966787508968684312189977946558214603913414807118659549820790087891054617158135142971417733627216775808577318978503753439750061869787029398524912671032102993199939304012368893381142135440367795728145415941175126308319272699581169981310478228039363424657065710273170941841649733087430272019977415813670286741154205219978273842194327409109946189835851641868135635857890560230426355274780946942417565114053803213128869263079282795027154846226430001285922012218893144222331585748925407207088793794934355870707774902877896072545699126368726161315777237513686846087419268295045915224982109061939150396311251801375078832776359191485248954574196981746638357311254387096410041028680580794973185903350101538161199205508907632463755929565767400087757565651027918891356168871533464688756391026325778385643813605101170503999743463983116851925820528623768861948657326176978829748283277112121172310412234143691395811361639142421326755521809627547668187060682738524273209777024403153352731895093516812147020184972033295378550796351710809650024757522670722582503120024569067642051661705019341538038911809685823959045202075820273997372180980808883265522185810745279915487100577484728751316229733887390286953077522913373452891079499450704930149699009855400954819805378745997293511137583168755912009041526322992962532830665224358525229017285579866931509429111790710431272488292425753550310487656255391483337617856391793804538007993777748401876857476255396202107932241014075600495431754236084620864879904479468989764887710652635798557055413725980699167339378583688835584282344991862682770387825023177841260841208986716701374159493155296859664724396490034952348824924503517902777762584668395929675674331409091341362404907352402358858098403799229332505348751190557009227946445380775852710538713668053287031661452393720437519238333196626994867690623155534006863846280464114331012374794445257796087915024456672271638653132286670530111196587363553326585611893415816254836488770950598916909631528628660243135250177589046631863687323593325738559489597895154572805961191157234958311013141060306320245244612432061554007469762391905090533687701038679760302654646932834445568813178832379517174153934455277926992372967584616724415860286199795671057622708732905961660821980202185789437289588968450941920936546024972454451406637686595135601499109961673658041199870662879048165401815258767277690977367579376592565277189983176472776410650630043555780776633364760382021152769756247941000535797203616176232975968492620260630595502811470188129384170606423207696316188900575944445)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2139420334093006322031607289858,168165597814463509832559810903691401220,261154986114869045418924040,272040779520277853895497740,208698694055417311694596511597906008078,921978452810681353996722535522369631905845881733027856,261159709220025824889837589,4053699314454566934,28072063234584859884795290085922839,4090296556919147956344774662171,111411501084,556420262860829,61873318955380588727822126360761867183092432557746305377114142,3050424501787622185336264333344,116242683940,265991427100934532141815845,2505885650621698280418381305895,37487999839462923474985,3109936301521524854325854935082,297428516826132819005347883,3436632779086633868915584407596,297428959638095574791591981,2228558062140731386156382820398,37488234042038052165679,4161763684406007857,2476107384224474260748643506227,494823455758389,20284638161718386992835151904282679,309518217924318261964445752,4558164037853124665,3909566521305339962,111411238971,86177912892,2139393735511185351965554251849,2416720111819003251632562542668,2139403409131531649038405376101,302264220284781517201021030,4053730089503627368,111412287640,94767061145,696962762476675882247219237239046258694299,110874171588,3945498561837078763,3733767402144878424183733360876,309513052259448690256648429,3909566521305340146,28041825343561477822743,309517775202462680950511896,18012958760040624287229965983717660,17525992734859062564842389647300900,3060299007143878265344639768869,19229903257664344156853786091100508,3050424500459384547833505519965,2179035628556179052755898243436,372358007887384040822151534,2179035626783418115436286220655,658573107769655231458651192534828104005013947436898676,2109692844646619476105621674365,1990801033883547054194610018760,309512757039468324679850441,29928938084600851515657081958545486857941479879525606598932461585067842047]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 19514795158887614895076676733992212392446987030577588033193497547294584974125052947303319289865122783043753937430286598067397392670512970703840293638208408338033625226579508163914527312216214382680158214767548737275932521465092429259845121668283685905380188429612111185771876761761422594503078495309183800686415466671711543249056356036347746303905631289728367469221795945826216980381235938188373699517934996099122773403868522216073124978020726361689160424925565799390725225284306077406079472553237909390937629615299657606009148908548437549302823278121851843137798465740276200834968936186112782019438281375495357373868819505332078428972564537734219351177473631017013268633820693013704416806962423922340002788355648821419016683873873843802987902403333975064092475173859836619873242682276271666276725331069184484126627468736530865393820657881683120783706670511441698558096494543747517067640663658514198766218489603509431808020085165909841785664174883312568581303552328625570433571196300292880022753605130203350921889218170590498063171896270349912195044680271333314069490808147856253595955651233134260075939359305675131507393819034456751607233840054540587874235121616187803591789824067096788855998881068977935532275979886738724686841911844836494508995551702916000675055531639681453300918038698598685016196651022483358566535951858423212456645216629916567493036478972822196845154155202994173324993284540995907284795466047528027429713109431032917015313217933865694677176148803496527277514069696508110747986600772080561316182314838667297999609503163342179193765193379924330862778181267901205214755947798891658388496180700858578480895778617794409951542909453354149363087491528998662994524423602104065459013877741113922416298408565657280022598235940609643259709292764620170194770388360382499644951723980662389614815640270271786744432575335278537767559638345678748046402908021723975259221489739225723595991876067530708567174342971987778669367816820428762296256277801653229751269472841362804949666768015594515581358235451358390986785213553446749435313599187870858944778083387419151197088728517135188743848184469304781054212114888876589642770861300033438704406041553344699229264525743432369088553464395941989527024334608754199317174932067381071761270343483765893085799408597091194958863679442288730748851277855931177058154041374253670899928509858655411379508998303481965333323043210103367929015123477167942931867002008972150087680770382731549258446117000730504511716496725889926184541411138859227456816307816345571148919807495621897415131547840336599101567100192561253371610157302469146011988117622572169673768654952573704616118614209838371486002743768299972447842501583110588835526556227101715815534632115992881640682082466729394441542073614481199948170773460340801731123831658947595373195244733443357216659544866554913031435921389822147895145074743425238973288498703723749893596918926837366693672284512500973762360380149739957118654392379181593924762265858612035430523783601399767842544628339853624490726011881961994155071879463295869401341249558061127776)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [658567624997643701514173755321349497177926478141463046,27748564899480122982871284213553683,297428959602000800630118932,2265004514635331771659915915425040486930969,10201415859687953944376747136013281606034132127980070410797,48111000214426741709358,2505856630793136678133264161329,265987294976232021961906741,4090296557361923859509697780298,115170056779,92083558988,272041074794409176535702093,702421235050549459210682821827943744543381,479420628179606,101211413143,86603785434197129435454120710903696442459122997917,27747614034583590607737587694770847,305890997743625403919833760,80426164181598482944836694404403698378,1128499960267508436530415581451637071902854369402821355,295010370201167567220513518,1328611916459529434739633652671132639828720,14273173885167586723653123220697379371403975410,90623138047791495948898350126124329173292937386756,2416724952245188673366395558661,83566295943987719833549622423581837652080589086385274374888203,3837508939079097100,137390788990851202026867787298636045484266614430478,87787281258,126947837663289957807561581,2139381648023894651147896757102,165508683246398600224103450845266484084,709458210276910213901051405919275708633898151946918885,199041508521749670586842150330351537147369074759904499414154056197913849404405,658573106922678864733448316523858670240603315114122238,27748495447891561816545110929382399]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 958882738793674484672425624006087186223693094485124887286471555365489490588869708236566605684604116402417015375836959612980488604714902825402183447693184333980422398617463884984088469687390586017795481959305475825732336480503350369861995205875884320937117660714724206730150088889442563937755942420792878188240625183696618431805767571410090120907360904339064929105565356659262924608249790249437793386165877150476745091088364101473070788348069081239940872809895042848563306753702020571501447229943199702740487816338944438055693289214788525450747569603977515831647534304679850478751667845289194860122144476336353754468861960447330552259371765304074697892214125994704600128408690115209899486642945505355804255290268825932043690387986128921610538419112883017489057040382517515798220990034969549552939059148274667342989178612892134352906748980163900752785491908937656270341418302944108304125321474221916039008153076237622056009001249021494119656617503886125254447836153663182660096614049079155837833910030891925739366575290149970676067231464112685897906040779712013742133387000071399871710992205940614604644262446503922180394090377796667195995438254870907610944393512299754754859030314155201566192954501689509473527391384082450600975178733048680313084867550219713563991841134733756218718226934227645235558231649855084415601222245363529109124791136162332553387842004685282990662510399098716221868287260400095973073337745170977488797613931340176332626804495956870133944352774040223280655031018446974376215116387973056160098975404877101739210529720224664869910555987574184125237950910419003170785019206507197069448527311824826931870983061800847184638632151779472704148283976286065216699382645192428815934631155366248243893590927727817173848529932821740558948935422232366946831296305149227952497070165925708424227893987197619277824056359950706477527273049072807368031760696869458169716594980940612676131768681944111474292841562912537917371934810566049786222585440365153130374439416929567342688719011383064846527437122077233350903383749944129823117676102301225630194501230430481694759255588482346713318360623863906375772577728668882539685639909672064880963378544519702763992184435932233865905338396073987635831364349128516811098857016750121077064259053319060471164309469449766490145064857861623531408477194022081655736424972632930065960395300329682457175767764278492509244703937672173382242471124393556322123511555817133564249596045991798456920561427498799752091009963223013954036164045656854462329569849984504213635068375851407072357846705291651936598731681631806831906897820805244168811649462220247562795945856077511020613066652062943296078121279705144581667298673199100194125381651408229243357746208172919494215129801263889877429098397313742438992865486051926825989520220133045272292871325417853744837691048937782435253373591401180834036465546890580686722393800607321615197038839487435538784342783203554605042329314149897)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [77586734153,116061749127895801091595340,3837508939079097421,102284041396,37929965000122960911541,301054261105141609619659964,305894982708713084797328578,2139420335421424096917827362010,3070322219674024808780246228187,2179039251644037018878027898174,61149761787264295569414107316995104138,400236461268363,3050362845242548155356390497676,1546306885697102685923231683514585120644495,10571751151634904949382713082058179659746680261,301046291355035431272226254,1990792570664831702307617152485,20203716492392018285215317063540203,2069121502376488532259658396724028643089901,547623095967214,20203270792871447859847963581652473,114632465914,261155133400564866099453436,86603785515892811852347879710063798402661855960575]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 761035869184796167486599583052614677923047827589686230385036750739595088455236789772013125666198795569433471495047595788569594045399800691530699497837487417813141824279099075689841767707748480775902370699898127973154747293211053753191257289245162185042241752864746091838487520192217470328256691393358051407113342903165840250825857071825845644463062055167702554827230860663227701076711036214398030274073976650119513516767243100829758201710167905335988068807684339112754539583551260220568980999999940688794573639643457247144455775364793817865889987203679468697381634892113597427884341387632064328922853978921651978001706034022321505017945660883322256018165388674468125895662522181740068121582220856386393059758745144412548341172112066438140635853595624414197916315101487653154496649642903284028886239289163743477629808325757335321166941173819786201436703465675208391929216254612327160657905907481106265726110296152176620931849294926822169142375444603194852594360450854723154157577305611965541779394637885630039262403517343650177651789444823535953745939760436469972431589240066984165528697738923994252325639884554285171575426893987835947224520479684400198716274826858860530482066010734810907957748931086356888520261573435673661664002473451341404158042717835750995393433556020906501257663395673323178286844311031911082352310720486761454635908332457855988840935726158235845774231540965968315776740837087514117823492894876578712470315774259175156793015530727788990182442508901593273615138828797080135607245550506109517331039479051673580182352957416938708617125135912478481206370676886117957864211460339810291072203274783156367970798338047066664043947527686464919332686841414529665208768579930210200519276247085444560376716219695414559099625599251040285824613237825429145051914768316251426911517425982892972114347825842446068232924727545388126211413381793621561496201905601053679250931650725835932432906661234179538170391080803368818991881521404168831517622151635787662048490917969951766443318888899436946415436529047807155490167525222412235740279916981821502890547021577189286383324774134667291495753870375037135718864919060149725269188976214503484246188315770129246954290167007326996042831919567010764360770959497877589273212124809614624291198924412022988142202798760080355161235514817895250171856799776284206589314128436691245873836572053433568402516277826633799280386992928467695945346094714387911756758923367920394338639349165455550916214537490209555405534415290840768181690088132312466325502079728212143206528809471247628876985846791513254020739048350003761117809653762278886981384796982246171983227015390739192410716050582290754922608840374727900205615831020050420696190792627673656131603264965635814334847840743350694828042743857111083474390691135233383814112947578410545591991333717722654766767525386384339953003290421005157330788067390327060961728277241692610497040)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3050424501049752415786249100844,424454711451186,3763492480381300654496773185075,1290496966752307733078944468000481214635692,2198847504887176918941037403825,354084893531827,398071261109982,2179035628555818883547732221666,1911609144309572031850237337346,3477198974897430275,86603785515901451266363437128618456920241203224378,3405119383647625019,2416735828444972180937588219737,709458210856729589062847706634408854916937821026689016,2971342618559463272347053989881,3927268625224671226,37487225105964384329724,90989048675008981545101365502844550899133369720830,2179007818539222975034119823359]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6681734677654152449878288524155503666159189555177794364849151478072598848141828994167155368360751274507956106891060919376263689244638189040254197380827929067300378848041121937270437410103102373400799128821370037116047531156066764324659463557027260764135217352900508265357222467010737977973227511388889310774979314473200150421040030508983714147360935364785166804281859797423610840502667345923729007111947325422178794792457923215693855679315425541155749872519930396934667222059126047426297124925941277922907646473410271355906745068247301165930404759383082129297108921689088412954847380202486762614845099801233328197334319601034697477630732048044409151869199801341809691808725912574995907826227645289692845454456711378201870923767846519713803200762094946204695142931520429084057394794458588287872494987285860423803852885757604574826766349260984454739979013092277869503147687525507924208975707777387828100639194636007471080175009894469721381859618973004241346210400903728979921904530931670095497133795069405709717356441598243278193928962290335023074672572987352690230315470827410607110955003162116907674594682385378840233654846552968784581359261933513513562724736050279785499649430591952159801447896426439229498861591495741290338427057734109453999587855797650972525873985873701184002738994899054646042915954859633744181068839339837746537735284544434287004227174317038910595667816440954191693868549490352895373934471026734254464612605558256327871598272986480681731144624689636744194673016006295838511804747006388658532375603844686068837948257430916145782773945412057798742918583731974908231370207055280738735678218600211738088166209809622612785539805578334954997952234418215583232440976473328195214007527990019930189836950621000427957778033539399201571785205584395371496557347037570532550645991312315996633564286410857439697190289639753990899863895169812508378722774115730979474145485974480664114643290622913377738424292687208738629606407696476049552589366573763672839782889936050795910013006368006786052966465664784714407453842115421979112035902906582323390303116495216964678526423218695929186454203342206594036196819535455787366497153197148395168583933836353796184674789735562511611973608956509643759767755182715422859949233417643073070764580819516055401722700864738006067638131737892476459801272218613617694638668454097567870061448425924479886101039672607765284298429000149936047018926093174142898792507439079595080379883765035687992766226458129616293091676733577503402434304889835290084397947206987195226047147744895048880855350803930746782143074800441449087138979313533004293476678017794836674580776008066863084389211683846934044815701532260682759815291442238944778031536935022293197711645195153928950056422111595306059092572482207599672070038107959690760543793971371257998018242896580972586807306254511498034507619795565507117552905675500802896827952197484899938891729700)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [70525840083318986578441534602953101492107021525004,162181475368058043733782977814295355410,3060342537476944929570284118174,10385792149421420763507960182349995,2535534550886862565075661627585,14808985312115698150307749771711942763263434958,301058836402152021991661780,1290496962858035513545451302244819528753402,1546390637446906521954538316114594988695805,302259497341747719458070782,1862103543383396468003066148295125013897477,20771099036027260830783769188671756,77376122936265260881420558,170824621822420420857765284842412712254,1725642298472486852526138173022080645413411298739942664882637276455245,233350873107337140795515214,2179039252381906781826410226007,305893211514775523403145595,305891439258179782158492034,2179035615567851761816407286147,10571751160274886921984666255878882356040475085,295005647204103766478234062,17282435448889567295624524204220887,162181475328440333927926145912268792284,10571751160278051027458468288963419112208507385,2109677132153243746825915343357,5709671415985549592414503584464891096758919679]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 395526081964912501793741437079185943198927374246251880775248171391753114874387021760551079756247828036036191635340124760201931633234722053035618158372016486516695394055616163947761744917578732350492444798828823235864862558262355122463008379189679983595489106687086966689908282965944367223318311668828043970376473624266591995491113647359495738150757088043460043231005820663742003094072169390043676227470352568924503674718753430856499927350943515461374594699731917443803908455388279170711006325116582105862957954781769639603169026452590050801057958953875457601716774701376339812343072041624196339921686782095919752765489389969314618044141755603481442428019743812008711623391607661094724021214767535067756468412170653056510359363843600853191549874452182722272625354703944687089572106338490560408817630437086576846726111762540626513556558562810288519974230220688064484876044084347156310970498004160503395257793125806810991650407938877050373212637301960026442159771818712741544452026151901157268083674454668066398263826698144529695492637059226353340409980689479992793959899309350775488963699247228414151662696488690895778236956675790999336987985693995000109394309820302497907447209632853977479599969438883177664812666038734543070028890054114103465550091640042658083685832636402140385451343995938389774375852287598684466136124582637371531161438524210741568483676099745855485739530648630853484805528757578698654311714674372816738462565367710630341415759219016240422454135968945182888081126766346619399681078156654024332757903489596114059906815763557385046204599150579060398864726985846058370399698604622341725797719630352753374998246434087416694154996199068576469581821361752890469613797776159307246653866546058751657377320028868635874014327307601944950996663819019200234130322423425125622314749956355935602151668563457797668631476755097617287256854164224659285535428489270733808153622553846916320110092292230425600958300612970994363038714358120128740506740448783744504165375332254390686200925348166136545904812996216771112921865407800196654617598217567249135693946991461334999118729866615926431274513642669407165001876392963839333288237960106637479288575012470667269399887103231405584043611808607897178598253293844181204883530679859463563507109190552007919165513107779978306698431281658251516121259152518346882701054119148421782613975081468713397697777585217260395009979367392774438518524001440428784065326996010059945872880782825713594344796732316866680626867159096782092697412509306927796905205098227257011684470742249288552421557014790263499640192005693083097030516327700119204288065937910538246154945748664843044146751805347857289373643211190356001428401299792004177267050770971403382108959593156651043143749441259908863747596101333334553376664596238850134170870422161810756692976138871285279786571521764074109360809188591930247015874135514913546441599980558050)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [420053980291623,265991427100954323351085616,157531367536381288274591199219637461583,454573966370951908428522064,719088658162257,264782796933714012692947540,2297893584083225794603953431125,2416735828444972180940004827734,899408565117529,2466248596231732453269524750942,4576185047931003488,305894982708748269169418850,24989741192332542303904582723052134,2169104299258444046903465124455,379621155220089734597255786,264783239637548587123909227,264783239565479992329314924,2505862676308110869563276829295,79197348507,123316337261432079590630045,6081295530277689520181831168938090688098994089629139346094,2535607094700829310595632833217,309522350427347334933127874,20771693319789194270916149055726275,20771693290774384250241117563003589,379640048090755726146708172,468448596271821,4100135998556550628470847840981,4558194785521607392,68701996413991220045452860053181668891759447557517522305032929,1290496967807309945118888387396112457311125,265995560126506514535555996,696981373615926277933395747456360263328671,3070316175045088867421323469732,301053965957243035391927207,2505848167870055866509004776360,2109672296007189433537034068907,2268163680327298889125682881454,302263925118848729359557552,4558058486882968497,152341183463883870201979826,47610934583091973749618175779675506141129695917141436374623173,5811881663341005079061217149304103337207550371753512575999]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 35577197084837227259748749207738143611107405706387960293622273872643102280599566335685869074128628851253845163272691388861345972309500632476063881687329711055059563974146347449096298950416474487538004730221057472516345998872804438730664989410319097465787068364382629739364483717266535145553994835569055525229631024110097999378401697427004537123645703073817678433089456291911164904805094125324680790343104390312796708998436602567501733044389121741243601044987023244017143673242739323542439822832596068676346909837822784060185460394602771157785631440950174849801536293766173227254601893483927233324771356296432466792394660117703154481310834824014401809731280070861253217226247331841764302091042400181009354589505632443051266920375238955583491274229316517191593058611029839829282445273977634217520015907478158739882868801933485251653954457260277701921166641047335195051509734983677111174407306744335861955578859090193483338187888711518659977837818829992307211390265085353388009291598063548195961621859244806467778746685084822366557990394074929767065123204134965363117448883443736289759293970259571717447273172588439296396197479300525453036093530289123539917956189083300164947805828365026964762147019550736462313021678749314740263426571208806277533080721036300270296266457260845974352971484804263453242269424898990125405727281446534615022348672105507293624198041202666089355455401673642806490712850640726126793799188136465261008921057245271073146153566190431540783089377474905266069678228577204964421094457574171573318093012558918728411165654292183550260998896174913580042183725040982401192256525885097036604484744048369830518804619759208385781857881661256385536490824461220274277610242671817476703967404184762582716992189735645232765313134529897229005666125736639554196093588644670214319042015568243170314906972634024372557937832726303889753305939911077897528416936449625252287631884246643495122819887899636528680702763421804045577142600313585555863511455908667706086542105986860847803232409064696272578570482124177678989219750697255845698415979683301448320001630921378410676162996598627618518204952977251224199955482146689690759720544568189939374784651364698303694227473700478577740834795012785928458585357222311746099614709476054981661520897536058142330402226657836676224649016550057541886957014178620257933103829703522797084790748574206419050093229191711142841905187921823142440324200965652691815075072159322296897964884477652887481610404587033746225553270754749321320621599843163532751068816083913849355580544870032314006894745225298919551495581829723583560025367595231875580021697676325204547565679717047921369079467565725430694661259481087745749348802120316106380143269213479859944648779305594835868103378205307499273309183926894945131243858108689926322122714350112401109370768268604597929160233891180856543690421597793082763744000136023558707857867897918778124436983962446620650169075700871070828)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2109683176782341885957790901262,3387146615047827863366995223575,168165597814470772981748274558362362913,17850659869131039776001819681629219,424454711583988,4269790724654966136,168166571102702846016234350517815420283,102284830077,234558322935453017459271038,257528946796050270118356351,309522350535433719813121426,305894982708748277760402836,2535607087173909205774525965718,3495195780149552540,23041778062448813420871201564534175,2505862680293238163808900162976,19229903257666706042718335434663334,2535607094700829046680624997801,43388633661179761337770,23041728504950476403140589309535659,890612472096173,3723878398533872666537685198255,265995560126506514535556528,33798524838147258459569,4269861101990127026,27451655842929079559603,222468326869541575621649844,3405119358683129270,3333066186584499639,37488053876061383337401,24339961183164980600138593871472058,20771009886208182076560847098258876,37783417958417406109118,4090301396164705704361229624768,1911606726310340855394103797185,3060269989382216441923482330564,82955118022,301053965956981317797848523,2416724952245188792127878473164,301054998974831976006690257,22717259502746495952166607808374227,500504144766534733341009364,504130922225378620865127893,3050504298417934283138130388438,112910814682926818980105691183646163123843235390945,82955773410,301053965956963724537144805,309521760131528175302452710,3060342538067312797524101572071,265995117188350610207024620,302259202013680962824381933,265995117188350610207024626,261151591625702691852002804,1035677429593853052940536809036984015412442313158895100,116066324010511269089519102,303476392731346522188424703]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 28094870057942160795451450160746519473129363905938111468027054380402045312760842775066332313447860672107129852019277162865274231021268152446224226769330011556478894508676872211139130836525807321900654944246440873260413134966828647579090797600603766242949955355766653633884587909175341025552461701079081827518101112786993590922877109429574740391744580495706132848373727292146186844376140440217731341134308576387544487588518162976330242652595327236876676801314014092603352492083014957527699888672414726772202698966660304580137320591640156544438717792606452465383391097864387511292610609581747905416517486366088156793194980660701844974168366283662111290227397560381211765367281701394821168688429756672113375391721843664542128966895083894546865153615765881496894358786074503076243491904029222107570192821839560280510452226895537786218809732663007832796638174038394041907195368518833821889268198182507441528197416628612446258278842744012444884882472902782386754865568829734823195746783148049685120191038252046900365694039827858160534384658316057096096845436112125373252127718881395014342052398165198751484713473362928499462765817962583409605261443968331491913075296450376462549394751394906421235105102428377153821408694509505465278588854118747523538835440725146219169674271863213262523948541177302367332923591762278386614089219229551440936889028114131113516173509428225584586191575746041144194682826932443531805884093632410726253110497784066025794955508842013377080075740877631339201930067662992084975094564773965432932190851329386026040479539931628833813843880968183479410526294832128743716851134526327460500850894037367472666344962133266082905014917749873920824172547290182127270565308609363153033241275521734121814984741911297562841950895397019116807604281604417087960346730440878937329370285182585861031735535775035043673758470928884891808503955044413518343132287955504169926182289095469166008491795504580968131456969664540658960238764159561429143442211954767781563242595306315526950989050043854402093568428647673341309220526077330373108631901246873906792545371615979939112607299072555392180808388294259961193786497757252906843784300039983024198745851480792471691923032032045072005631520960005963029770847709135060999476525502903330835293125572866410569399262876258784975654778721592819026896853609644135020343395873257530194640384583068637422228679263141621334240000297630800178223134239188767676620913714079577095493561956023881248244664792637191352567392068320668289259131514217895833322260048528282642525049985987477281123137212687343765652771406574918554414321066317009965274748223524933482857203027135834274661187743358044119175667455149631392095708769732855467377770690169344968439825470100935621793216763657741198580668756816815435235033369359938092488543301088952356876652034839506061899006416794196713141056109362396050889403562207968197020803556787667391823373651577206602566153980270455777108519061180908745567250794896583419568613329506618241801915389)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [897993744221372576294956446022532201760038465638377057,3723874771756413842449961330275,170161711675713079467345104061973800550,265991427100954293017421442,2535607095586705448666953328293,390028775614159163888767150431086869983472623120053118280256366415,2535573241236033225218302420858,1290496967807468440136626981779885325985717,204721882053690035335603417248200009660,20771099036029326866120024658454462,168163001349093792382283032612989478850,112547045106914817192102840249662551553797555136464,3026685059595020241,19797810808792585558123725877848020,28558900489821163078012919912343509,276875449492551963615864791,3050362845242548155356390500312,3763492480381300652296139319270,3464762907898591846138907772895202187595494815374034584433470164084730,778309553259340415751451198118154816840025486129276927]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 52906732121414683606053269768353935153319196226552132431829880187365438616718791860973835434079449343177458079131755403682831583133388775802767417092573745938620982290277607512749041522346754096749325247557764964175401306015021843745373304436416511221819571200496679200553286521318588740292287987060093987038023462639983485865842042508725268182397016014685006460288550337918145927646432724442349693088296231086614666179322606531276611762193837351350296914143014419567950105589125563633665318034545568937174952520292381229486515909895806929686252285435387012005365914610539309680813262558339652860122341655934336450216516960093433218133995540543165415516156462192499207846779698756886260579238332780589515247002785398623336433610394984400648593204627201501887171747400928321691976665875894070934668625781432038188500569038827224061795549618326359866111579444512262120457618156948110838307944327464398516264442854266390976983996133130919699789806272105075375858720152820878885259513552563953023125411504040820171575698073572172377734675242249502652711095597560695657586307229876689477813664448338093416843423288486599485510037142150953029622861449664455304945863648558015631901380660585709020623866191917506896242895387882384748263630185948127834973884542549715699511638476069698304024581125803922794468851461356996324204152795448017418228207409184103871108085898537770962783349882478318172593151286655480454491123449322664246788985531354730534414785084505102051439571521414901136753150054862538060585263681711724255995222933293392190758648408932014334780014196405942778347623724661674614675530467557082891059497148998221398001670464080399498584577038510457412917949598083399761082814486479904587058211293793602007064706380821797362894935503500777604086197413816377174038757485465138972497375382660994216789512894274084769091116468486796682581977760489487774503213419535353697696780095882374763805743617932900653810096636524943742709879867673085434478564263778024783726979434192123511631937443093469516089760517514442950880919758962855281268054220784666087390811482856492780224381535894135629566029631408982500639156114218087658596035840431879436125358372741086508904863448900045004522934809765972893575284217225082060083922795701876863190994337992592065010756264752087091501916360065357809648467978008369364202558270373125219628447289264496918124765010065050421959495403333033693271464695978670462357512280058000674723230018823127295849526228469695901094304892738343077277831534449292454889512843036831705488226539900478816925791930237510841834277163176166817106371075033381684666291082730308908798060754028052217911166195007045122940831474491686118288575895996891588713281162578353648722462986819643795753753361638132771504785276259405089048534726660958537138440913750942653675004633628515107301197282385474090703785740638428236630)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [301056327410700413224364067,455773889440793453876881444,696978715322273208257674721511239638984741,17525982839799900907755025402112127,28558900489821015504082321543571586,16949894965458189108570498747105282581143103635,24015403015424706445376282373138591,28072063238211637343650178900240548,105505990956,305893211514661152718235950,20771653697246784639082452967106866,3248636373645349568791164758324,2416735833167969238133473159478,2416735833167861008775032219960,19797899945311117383962035313617210,10571751160277077422221860636500841448540908027,4159633292952730481634523884028,2303310207585858150411342739832460871870975]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 79293903729708104993893681191921983894407694256449148809823761248007875487298364289236824303336631455932327370494339831579596999375031475922901488362289140366144810990332523009631546774096619140801451606739952550854680014950850102057816666141319038004637120949584608982830709171909102353544987151874224406983154782162114166863050408753028653877663072336792401441310356537828629972521734332699520154097711766778284710404120354936341103482442932127745316469753535950312443059558057574745117864214369195811228010300428088868785747451093692724294044190342031572294377290663739040632065091569516752331851911603865421541414538255486519842741650370987672832063178609562985801356081280262261129751463018677924618809866338421478250168284775017355825746094078652879953888237072265953902981250030662308468728175606422231527971294587486116357916334239576555027751802229879088336264647112928494938297036554714620799606396491214202712799338551230646117998303132074177857313151175130331033526582013876562194624475616002726778243248403028459110516848537402400363700235667980712671392676187785970407975679005454830426972885296322629354878335587959498710652117576642111286393695165752058861082422706167040406325213086868544375431400241908941222518947456437332208521604914500627596078760907774809094618939084833190825805553387991474353021202498637753774264533780204198910852418722199795445604999675890172593932714906067126654783623583318730328567474167760450500583744461457945620559059739232838385607891219910663403177350629632441775135412686448880851572524031220318483058073790860591997417936095774775041075742817864009061966543792692943932065297701985169933187631467384249713638348986325316990341738370586436653552373152021457979293262191726670097493769934410772668849010482305286563060174381335821370795853795868212115339341032102411150791639378886406919425436923164407571890215003942272251763453087230509642806775208285222063316893034169529151100099688373233221231861839327284189444233396184094915361629677423638770345090189401138583905458897540042801952551135259790142080642261699372926288714531405344050295175676096958187574955988856588578329617347755412939098208152342251585903350669745607089750040735060166744484779035597450594389178724412344645422844220133668559802365269318880662280361328528176296182587598111241982760760710147741248969556909890661396886160266582712412715169293816399811234873492950406591032148317519293536908037785349356028145989991575230090180880818060815575985133102718563963405577821792734773473728158446643595574066298304004166684970790820004323358729963392642239854054264388302176511852636556298512895879898963452500816063318526108563834392843521825816345705969340803685352998277968446480887286275595244920862303718170475351125573982561166037581518213708708300115004177357978732012)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3773395996563116707419160848902,24990394841607100896449918491306505,264783239475361793718299147,302264220284761710151936529,28558900489821163132080308454697490,7577316526049342186625734724458416269760192118114489084487,696981374102783342633197795423546388785737,696981373615817339214514435456319727086155,3477198975971043924,307102580146509050560096853,93912587260116348552171662807037935082047384234743,20528145930081587399521618172488444,27941464327538033182667246056802376138588198829245753338250064538904996691,85080409377229439161536486642496973653,11330156183401442001459302769416903043291851620,757354908559954747773460519833364653822866709033659245,94769097582,3496090173765515949300024945519,253323909666547547025184838319983600749061254366884196291991861168552240393077,146230739408735533239802156070822620026,214420587247160903036086297016604415159826313537269902095534913514758308277137,3773388742565441130877428771731,9813378803598082465247385773920102653076843422,297423793991231607647447967,2436495719490221147380610935713,1697247901039236291440758608073575947691743419702644163433539826929692756735830973,5223376428480020923913871745604207470199563873487767120844,114095991757,3773371817308602417317432142798,2416730997464582655828363455439,85080409585204574687299987454724549584,47610934388510200751383447950767372808682596124460000338947028,3765460127175420885,11463955215391910327801390824270022596834634713,11463955215390611946575209965689235706370370527,85080734083956028188793187924586408930,310731423965091321491762147,168831753443868671742296688477848349669,370282721416811018052842913988644298531405874069016874963664284671]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 601550251625543469619221149411854747937252490316986237025205944726150598095935520516967724482410514618345865624619905074719001745740608615823174137470365350054926978089466883711408900002398853613898167089145592775171204729354853074657278442776684163655381988259169547287483105112656279713867178766028847395960097664173262867690872051162005727662683786484866730087934278414486886527935186316937149939673596872162054562046572420047714714574711314732774338695261860371353812296627069440542439506451600299080370130753074632015499361966989932847062121006262351728244276783429373524721958222673813491076576947596770617549024270172837289456440363389593514204788933556429592510091423879740278899499430273928658381124438007734245195869823952047081716361391774476704798632838686915712986364699339869345977298169420980125027583705674957553988439176848521682192387789757916793062366851951328049627697104115130747250982225046477429619173468698011772209270587381159431316918190595954790325441786930384626674431871756543032825744069424885191034596676447700988814998312549596219601963860573955648525029048512052567951162833140908192892869471007214930617268804374965821979331896516364448824889301279568204013690417661363924599567999354649119297501064002899966342061772743052170736346665186337179220573928466574695388598968649182924504416920021525665631355488824904946272000245454855721931030130044312611206723705971809515023464722800392073934885443099621644811893447890861999707547850835321334662640712412047677293234693011200721423516338368283939056398335970450605369307273251322655271115047185495863844183618946264176069625354165624446674535693608136151194716520141825777512583094718370747750643930984323389696625384692986611002506517753520603200025978419988291921734359899874562727323690528028342575296881620852989759684687760291696004762052166563112161632421856289538021859228492281807755124274761686661725743395776353936486906199645853168922690371831949011511910199670280345907496682598894401925571159373080895348810617230922246120085747730598419919390596279687255258671868246383282181439601970423728437841664568996540381970548660482249583279037125983342704595978763550175366207774252140253094889416014113603643618755694886271441787965268526204382839817422711189096543480052824651650700198370926841998346368720801770135230997269532616915050875360076285142167638584897145913316753375655792151136563932807201499481589785552290107096165149509940349519514042776628630865465374117428524350604850286204309101834720866244474660207690329248291271408990375027594178053142738162517583688770087843708993272789145585452747555545376834029638573795845669457646170799239549591830102171735114380805029182014182135271378084395574776208380280852043122874867121179233967978563818781633886803963239704176992914961557985451047745954269465909479810958155813262873793355803034999397575855542525165300577510733101785553388)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11463873529012547555176876509113442937814035640,2535602259293131164398385933498,5441969898852692058144262135311491843370659040,11285467567424302570044590762932256045766192480,115168030049,2535602255455649906721802562917,22717170371062191611217722778856807,51428123608922930552407256345872382100308853622173753858600318,3451282951640989457113481286780567577403429671112581422697415948021213,51428123608936080008037362515079484425303087286995150883270119,7552904353548732234156410300505515246455525618339352817137,490423798214130,295010370201160965587348979,138852469034103810184191879683184692641935136304634,19797929666752393744683551542095359]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8385650938949405208362494919634689821966165931467784636326993250254689016647390570033950879377037352527005411083773277939711405183129962921598447495835340886154262474742118505866861311193033097662309271392011397757446893331382771773226139589965082008795191647061835720478798511056816344866437545742023446897451523288181067059415299855580645080487511454165608596961862295528718925956576624447490112414430434813403180731716610068362272902844451862668028668208399088956742219765900442001143060663207145075871739888297002336389720544474432795626875341354170028405009994387764291463736287769164527516840176879439717219627191842417800082516992941858541545733055350203988391713581257898146154475128648657144784033222567709839864709521373814374018665420839608080544930899536474380008862834386293882173501979869695507924224598088541343844556153118924636043333195203572030015047307487491329712717508806883584372460165518298066111549701608571057121105567450729939478158129353140844806313807657346694571019424303537656268829979735293989150817805994960323765880054523097847948723956323065396037257074642736971483387261273136094486320333156936371918061825596283566895884417842353819085789587729521800342587154650265555803687145033575704597382054655176617069108525918773114619287082342121672566692039461613631039449264070371832298564371318495799969791026106682402673441427262577705831917697445026337695062355328592890243917204722870279912444555828367300242455165100021266218118793126042083301376445510123069228275347960695575974139821806912490341557652838426792688484252199530854632558573596858453263982580419164231763006945333372132945554735777490059344127940741762671096284339303284178754283813037597409778540008202545877143742270538514279771328249927803240246718841880630471422445462412369198705636126674523234406307834243281173397017388404816154047897156933384440089485890370217978007297021432169300229928976370077457537380903741407068839944841272141716996452258644352489104634121832631317953762589987135153169004773309030325575318989955477997217685238972741392461908624842129206125591459904954307509186562849374794580667962494212208230286649181351324408853568767495520423625429418824915234418183203574718468210985493769781873732191912615177695429707973189362852464460660312133365457259612551480723179849192750646245299819132340000830464002318166356565713212390490408343128385081659529446994960049077782210219081449988395375284677843976227526404542098080638711504728997984191595525098255398232294529234190363825140057737248127906724444919782092095867220756399893940705548980200961359189709127900367062214196835389913401772550858635663875744703170007294817753020771230631374721601480235620176586634940126514075676130289347907328697113165526465786787957834844491420783247169052763249121874165675153332103204263451724355581)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [18824344284335838068400466421755393,26936278004921686411288137909546498,3060338910847023991884305280921,389269533536154,137389361541685411902245111840494798289462650220445,475121129809183428032671647,2783029452564056233216267923362,83492646819,2783031870710843372052016738212,696981374021673505213704561492348910579623,157531368140534720155922481956190859177,2228558065830782835010078125995,4125796476146298796,1399403277824377203950210633605407193575343,696978715322273208258412104823851318521778,2416692306525116163346448134067,2416692306082178132795305111476,459410703171527897864089526,2416735834053304840882532528056,265992165349019642583461818,2416681425749423212976353488828,2109704937447094929489309872065,22717170371063667386787811066916803,1109322436390870646735111729093,92082581446,23042055367062242444125924841893831,4017692511425802184,2505885644127687988262537408457,3333066190876323786,272040779556302252867956688,685499813044174810103712169734629490701184173063679964,3405119383649791965,295005499576070600296902623,170161873895381872642808096155173924834,27747505066844585657975377033474019,709461499503349228955689944377889322874990096061050864,137392037848919196018755731701207065888461243330550,75531409542300122083917530613552451201504854229949220101304319]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 458801901369792532744896144676429285100730701640437468930803811658996593972292749218979108917675915001337145157814795925135000075480196660694801533916947647410188101699984052671135994268175754802301184688500459172004765637384619594145254454348084059206466604527048055843043798375669190586572939662157210582329332019420821190069474425903183665367312071991063398960260056742665887135415492280477931085177715563337410685871006317883235505071211430794307484797529304249059387673298115137415940839162252239964806639736654998953819726393748161094348574224123400025419392405373024587123756855194577700840001913991534771589330845981904399388219387065579482475723840924891948978506892309012652338317494350673471359447700294592641972468875097057909850831763438437670611961941733894627494995751821757441275056581273627268712133661233764233600708362074538926658851187451101485510404387617428300027467795398988799426757015257540739240111241094511598054351853587200750639018011751742743569004985418365385111831860842693661323153015479660671651638767082369324171556770134959582135100264555745612562054837191074136197984010810294656131460178843984548956041914568524372131179906253547827651537007785468482482116892703388010943087845710436410645048114347327709223988998331607577334058766340342057399162953260660083627296000593489364054645158273414800038298428593245065656761242977717851810159074751942514209450250541525309713383547573908593199900313628943566476735988090859458336892971263238563495557089815821150437402833109325234473896415246236426324567890757373390073347510460463546772792092515271387645547652609849417838240333943787645211861142259523112243032022797160884169584275789231099346551747570176455357418848166435144445941174737962900255342386524878463258487145197721639726290763739396408506763866554060029625008030845658785318938624252493537966465297488331499630458612593841311815946675976743665972710875950679717455342040521636733662205380308681568989762472286472603494442621459074309120498437912432351234048131305233861299375744090925663263877666658689768344263205209750492055556393320873992194500415294724102373738752775953702468603381471996663401198200137912841156884976420937800626422097740041152676773539565832648559436601901090003295049071670390201993977381486967711494255827546630660923225416127325471659947505379446624120210153869281869286916775255732545839111825212901033318985779176764365625216924093162718855068485231433648398219277028212829317379034076497668350691921186918694000511223523035612944883618723632930518162779394187637869506000777373549264998263458025082725059987212550173513249731584288482500724731481100546058436648934816505496216576910975479017636834066871865335463927398824999828969042148140376415183685437957876807856204811184092596813332338002611768189695536392973204740817314077018879548639918198268260130745143666112369848694032858628884317628534341)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [685512967986332721459833715313222777488900361635147804,168167139277597021222268239868146102302,2416692306082340262381890449511,401550723043577966001212243284746214504831793813166626645964664979,2228552016921553701824344240276,265996002488025729397829781,265992164916654280972021913,2228535091960079097015898353823,93546676540294194531473094148765898960849940951273,2268139501367932499807410204906,170826325673626091060885595182437904620,295010370129103371549421805,3050424501787640197535750566127,297424236767143568129863923,2505851794499436246880338620663,696975387951878086046353748768245974446329,409066645598459,4558058480440291581,4558194842168144127,162183666145628866205820840077418967298,20609364655448620215353684926869765,94768967943,3397062224620361103849825513736,11151712112845178500474728578559920680766877975,3436676305877493272646597488920,1377628528032064251680022654859352733036933,257528208475795393709126029,9501113907028401423137665653297578131002798478,101211550095,401545901395656856357742093617321736522742666062593544647818949035,49016833663468863245103503310482224833583699699652497750438329,2416681425749801565933056668092,5811881639222436593381040491219038865371416995864921682368,25962752021863400093065536457978319,3451289533659218759901333735494034009378221520580632250082346684297727]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 11119378482571626650867227605538200959663206761269520488268324515669818358311097512513695365904043088923628582271331990845458247237096859833013977865208315967652643511095356601127635594271181577602611309580224140280565536668515602051149942057970610335151362897537307158477596500570318526703658671665331078891600513797186639158655691774588146353680201217619178366491960001798705241858625295815965061652246093883647286646616682267182568117818469936445737063258209937904488890202007515401277704316483147889632063392725507863810558315847844938475737317721269510619011197869641588483735117778854291468165019163405140844592603053413072897248538848500950849536262189732786176076991839660443122705677404084321071371666790160902966425137974409744294166317657854045669338691954361316871921947119500324486817637712514477997130288196136217757712903266814584796019282183926726182666313909976896333736464451546457023173333200280556119997547340765368044215747044961777165051116598902994953896882072054883738736027006138888981685887489878016666153192956073716434655013406774411022392220414577152808577113515833454460555330805742227969757756926239347960901435888076437519655027907004892713547661349214389210539513985262259197241836093479829249424354919060351117144031965663950237350132297072045371277334791757388888408707507367726239474028762496060205670222619417321557533313793596422726203240763261984000567902817580255340902463299020945532555484206319360172803505982692751002393343993089884621036428207299291079746523606300288210690368804746080080199376371300980389733981188301806881544746362638150671421477170996178160896027243490581772705386369356526409276078732763677593645455643017551386093394217922839260101500904503530209585099635180265848521525543457320190288523490109785215946109623285084222791844750163510410828876980888220117847598042240854466205209617540150109092656335596963607292716937077827165225517901180596914967683239273180665909588391289097501734913736359257428855970798706737797710945685281525146271283080587086978261128766798199697666696205996874100273150967794715984614634302416354751614626718699215521023444046247166301045204651161923333566503703035046370796301160893023094151719961428173231778628163572801681722687037526244344551458512173949166156141297334799970683000319133062593502138774047330852627001546491851115544954369879098202862537413326033221363778965044821419706929775539691799563411637512323212014210297407525285268421023847419850177931718565033976656829766138055088759000641686757586055796681458229916470593985288775021822045547160428857797856575036056787631635603164408077659774067141068487208499984371608896825340368935044352891515256614017048980067749194942520872127026941920744019050635622719241922488567513839808682474154968309150160397172039624584326854729026996587194064859927425632603324165963039109019731496)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [309522645683343297752052233,4558172851126022707,112484987677,1862193276983472151158812924034259421442852,25962752021863400093065538874389288,162180664002341997041261789205217194945,37488342121830962836419,11285467567424221529577760620683263258817639406,4089589554484491247,2505856634630798015998032917491,19797899952564673256254587729523702,2505867515996462574729607918584,47138245260386808515412305509986665814293522035710,233954512812614968378001886869652943871]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 8652350957549686679933355648800794471525286855432363038946395088900902502710396943983059204980839227049526339723321297247685610667166150254408232025815298113207423890303989483441668512367225359286315014804949590651254096400429271316440552891908345659920842151584998086249890128331233800974636072649544104406774085733770158303500678219079063919995649333481593543538017681049443485256565612836340007251861429189181937699494532830774866764362373519029781096435151810157016073012592343390359600683560538150898120545538044113217173198067695356010257366108354673679960752657146132892374270228002382922405677911730992762898797849873767103911961338001106106310234119906878508996137098467222874263192251358644898017854937183310572278947390836082581392768924630765804633249219148394207599930302187730423722491253469774788380758443477719466152686761128256715005062845869806098745707145747693346453018325418881182850372956354962049037424175847595974817497297795239065762406977267319233831910337041847904074259063512229860920941338915594705322947348888628128816854055230005379435921334774922688822028486270885520605868547300781504092330192845509080470477165816865611455623496078927002531505113826816154558565445014287965015623566550929768622139437556340756128447986090576834954572958839960807501331640580192347465935430757716646310185893652993296197124696270520371446638448079303694429606007997637022116397060243363705425276119382213904773248962979228733476230295664425332504607570891518484493941400654714346342174587551745317623232726959529179209137637088499180711628543315796387212714665486318946437353425000013462876575017591012083979723895190458911186134123719213860151881147890858722426525992696309780750616064589585510313605283648478809225048580590240268619230421595036408624094948886548778923137663217104468378144313042205339635305766635038507421424262387081933651026760494708128785795892568867003851742942461635854032052766779249001902436797059602572351910592897376636592029112298150477394379618904712695974040152622580980924409883998252121541127871207736919794565931207716444812158477537319908505553446714744630102934091577192676008124851632211350161648568079282913757333422748905906838256788196652816375707032295694258753959399211662930506762922129559048757813946058869864823325011965298096335366572833032707385520036514376851244663208379342829682371326501474279604736867331523559814865465486717557582913967288334404115024264628688285891188311731182442044808471190199767201470982491432729592595256552385334040598928039563198144673941793159619689205642330290802112145554542742420720230029263179869440901067944528099835956845953756683532123648194262763635238459230681828469906214336494060979974133231229622919922411077732235404099239989371942073982874493453469278368632101478715485664333154267253398971104066380464798041597)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [128623429618037046451552907278695825465365865870340,11285467567424221648429675798636686682531214376,1361291651349899485141835876706078442698010,68702732104645596253887412567506047972947137724547462239729007,11285467567424221529537862084139260574789187061,1393458943275915393967061000328797851530687896273670463219303539070702083162181599370848974335]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 18928514116173395632294710589500476520839823952397757158426034155502031923068591052922527027481600810673467669108183679276060472219294545215916103772731058454324215925675393485578711363293901745612040260400263240854411795472007247906710881011995851519137833167724151922937106400050213471927485973321294892979323004477132158611511075684760279486122596046676901929229079504303391351702375845213601055014569332284589285984406949036815898192396808162061449993292497385319342569170920705205344506675052182249791938492180242386831192292817873881534061841404920225986799566924146361972728208545555381401046208615937462763102102844739891880228527735546539781043031864619316021020508142041697928224276661734579784878399001217726750267895462313225316375906025261577312058362523432274664194735418803600652897826722398975392293871792225777862302171644687711523313161689883909150943807456079331523333835464362913638659318275525938252224463829047338512742756145354657967023703442423648406568559958042965892641285871411593603044263718834878443546514536426804327662404053880658130867098273966064096969812057051403033476541119441802131257788261787738428029454409484681895416965706118775489836760557964847803870081092836095490673942693725398231350301518360259381237686357151750847588850006971567712758429223175085549789873550831083050631409878504900769875873892594113927892674941093641468749420311218911429980232677362729221401637669034943702716323400469100711324552018480225030145168263003855040295667296017525244622219132717760915458802806905395166958254195058639041779464813020873629281292031406498969234827880243053131041533126039855823117692020099457478843170332427803855733342749854589225910808226784773739280914342022257999364678978288815753457490947433242085796635668849552504460211981321793203713301172524391294425209342241355819525699270661057647469295390950174230167376661954995227641070409658542943292868829329513034757733289977692850225937624160303095578179188132199478585863894254195864660240518405313906149959771284438954106052099042850547047082291565765549156634570854377443995587784976078421773782522585430117559550165305078220190864386244369625543823854709703719394596450998184521559714975532407928961206547234195397308758513422143924527355797147229081527568522862616896663524810665177381986898418420834516859434794229496763344645850631197285471627113464149424084662016653369790303769668826406175204963637994083923703782746183728869076952348344428937153439781872728767659828543114767895033931057645572418853093934406062641464422627627563956553647588439396555995304364269300635894842754041786046011230553400166328121398894670510131478184023645360980133010951590608577210407186454479194036221)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3060294170850303987673142146724,479166094314860472079503194434721033107111,1377620552664089542179914426855218902120166,305895129814229720977389288,2505892903438169806070763796202,114094814955,3060299007143878265346250651378,3410844677144820818624967164832318180735038407154595042335742003427075,297429254912105949810079600,2416692307115448039891205240689,499224455526259,3723878398533530322596187125622,3723878398533872686328894502775,36896874966500615501697,302259497341747723753043842,3837530919917467561,1328619892557710502838219441234607992354761,92450550312339221066251734096724679522892081051610,20852793184773992594556024572426205,20284568798385837750768040214607840,3397013861535927422446241200097,297428516934245611226216418,20609364694138969386035817801267173,4314007829418863141499434238907802335229093221825778274070694206552049,212691976938703279594927185695593117685,259950487946228248299059191,2139382857245168431125590849530,137389762993204628130150174554876675789666685401087]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 254633480432607627119909747861423607481455387043212719000685296620878113972148092576823137902950032067655697563431440222759109383878197157327954881762225927425302269354377816094382957266388145517490605830064107467976835403407758277338732050583516637098539473434382476334210294187128757231845175483680873370443819466158692058180937292274210454458589948265561889437817992198062831956139219794614911941521908560084004753171798186353167558454025354965014622752067740784698005454066843108855204791794729008652281722674446161203976204175097049447219650006964156931109231154553243758129750904792237456511202994928582475309233233913776870617431550082027078550857994564721062741804591338151538525615138060309048504852028011625986663897897284445251024236744876789180761422397788429300093134846213599767334431408950167413007766765763145622417923246498295759674044667795505821208840729512457790328429583493110968214338904340562138538588582174628131769348278286755456583119682458684121403152115647143577623000250010848988220946276196562224788791663659092665987871913542774517096264662386452541723287007455581878214130852274798245328880775541228918397590602464988443344129300553937188478729015529535033678805873033373002618100468901133487066583190320719893892709116539663089885221193636498496750401125269263057284564919614040458721809003849033152140508051262610921838192274422559512685801788941856081000478881919427623999697312124911786104464859259138505614429702671477937839578497986888208021084947096429281700214523857947581271633309956765512049496556394540685354434679871673393329208839579407747465710866707341529658371871688453483896632384422567338993981625937633737427799239614709092570558372871216098349890998195399558709926727481418255183743762682687507463171796161815436160063424763951925635136768552585769781174560044679706212537905829214882349856873080512503838204570918941176198061099761165283025527169545793540320716723194663908482731246302926433040980435724342007957488314806110963355851733353745326216411487989017227181948594912313535336355953585099076623517661648008595035855282726780224585427019874541421834392557263236510125961923601939785770190017116777390278185775838367561384468536300057598907349205039289365605918372179232429019480753544089110638834423591411438039399567340117411891802811898937217099194290706007830262140968733285408922348842494577996724655119383200371545652210459928484525965040821033317994934846278880048890077213054605853298784498322486267732191418489754120583055592481874935007544717716195728078410400157163551706964568251515190169501773566898688254519126317305081309494758339937209072954655930394820798664688744363684953113834706763217975290439944674615933150704501058922409621287599264222943433788136149307805501077352692379287016156269554399133047252158532561996722503555488)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [701496472123425,14020660530683201468452,305890702577699229792876582,115170392103,9817647000872500141910957034059821,85080409565408419114107496308547794992,295005647095979992025806897,521214419450238,309522645683402679970118015,168832240291037100947065610041845954946,4630261235785152899,6204251407635930411862817112551042468450652091356273883533,19797493856242811365009198813198738,162185045478236145365597251973906315670,4215747529126623639,20852842772493261547406714966555034,93158357413,3397054970622685527308095011238,5442024346025241401983044672629790824733653417,1377620552664089516792472214948006233291192,112485382585,3333035376366008763,3333035373681588669,3333035375023733183,11285543801973417929122377903301415178471913926,28558900489820572584035370503420359,3486193907448854429448966289864,1399407266076351260601540142515215710927323,51629015384401132887354676565836373593608483643843953206409696,37930955899807081413089,168831915732862106970707444338844285412,4630261235784366565,4715999878255154339870710883453943602044144407211772062384945205454251733348046225252267462232484011421645311]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 14855776297987757747140086098041888520598275407376479366707308739693484697448644547877582345845219366388525664086040375698063836930076719193428951226291759691134375284258561506404980631340886223314891930322772481846067608069819515950743544982441590026144309634325644500974742621524037075401225390318688219886153354977757431988424203258207233227697740593327791749974889696931539269395481889556086109085004104248638509562816726379770209131488043222781156333378119121994327449955689478508036769364559932518099651602002540931029776602984154911391527912803387883351759692533291212615851015007927770163404489834151391255102041668592904548465245815970213164398677578816513692394574465100874272809524085485458783722807488765089525039505256770250798723045470741548789448038018053616082563918284781951481463222199400468382939731828021037615889491831081130470663028430048284656461672493442557933658863005040046619356382399447525067724518459732502353445601533461638069353847997228222429989934338473448205589671206600012388666959570820002912770013896079023437634455624964474205162271775241866565114720294949580744523046468616633050324098325213737116879153791514451466906037603607030815053309469798354224737604395404239950375021335688590709567893950563459250468576223826431607404576052346520971100185676669123443999405037017210614290800124357380662333822358260854574591339821618112799800037960981184368869178139761411457846290272249483335951992510458789526597644124588894423038271356875006407788155457525980324270781059443618577948960731411500045554535312936354811712718524246380830059083788057120721717675165428112964835200768707234548453301595943201750445702070364601541425274880565152099566336422612847150740390919332441410641827680858357314998008560876691460508714137932620942557441841925443801222037781800666583855629740536885143823145264287921788046493322790011155345986055128638868115994541455982467597086497305763859424949221699238574244242781160268064181765560975714832141268912628640414534780330382544871443443178097117320484817216902406034560082132225087746323614911155816161557259505838424466535429519755339221742280232813094914159421163903714415320682496790593208515732218860337787033350754149324963147547216945086093620756728469869340678477744459134585494253608981460143408815135101851641121045108635183643276300227938019461130307034510402952146290454532597652296655892955025494525495336779123926585992719872590060642605008891728985129443125523794427689818214729802494743205400068701046154326481979091608224802188764539282066674889795730870287035788671927843274652638862800555610885881342526131608579968238574635263296000210616785832542473433338923317086931727228726138102011883666514175910185841335875239912686597208026356313393972902694150157194142315193224995495019373824505974427280356031955566605100772861222776696030478208844955676004206314551577162019229344474349980)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [302264220284761723036842553,6302382014662566931666794547769098085898051282936789547682,769332280611826557356530802260340683436220349102209719,124972663165695978151328805160670423974511626730188,57997752392816078764749,168166571370128111890487302811056257841,20528145919205092486246430766414645,20609364655448620215342686585699126,86177987384,424454709590841,265995117350574763652299578,310731423965091320418024251,20609344902815999590219909073877823,3050435380791761079498494327618,27747505070471805856702433655044940,3387121226720118195213126384461,3387305002041269466960492215122,420056664554324,3441161375343197013,112485841750,4149722514508196734446762539863,3405066582124804953,754366137310363010489447395220027155772071492432870398,34978684119910397164543]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 281978619870760785723646940813039335897287859515333266171196607550028544807375572797702314184986906279862977864559326485649400431367271836015878413611016623329887454107331844533917624464337882610068732599748460875702840268464789739436258893390971632215443321480744844413327809525246341365543344508702496265559282362752135330834918098185042063584222687926630051804847403414117932065170436991568412398149301509879665536922180899188635002009949241734672487803981510580702086956968847074260525860642577289022203488808471437108612482029821251851595220596765138773267485186147779172466244572733296160906956721799300262115730181124572479619648350070923192967220900600280681074198232657738898171345801718900530480592301708105258740824770490222120891802203494752778037110687431739642307428099289028017332268110850038562857945281627985813612640486923980574142014948950098339452600556492116843509763825528025275138524874838918842541630853077436128484811798449487330266412935330776162898545520129168761088966122820594368997310555252143456268735344662062126709074347358907823106999545168181681915383063846876638587461368422588367369755838079686829094681753911524873187509373432897592736553778626073121887631124599607063258006922378137644232994518396511897842841692819142478028516708890622925812533587802633805386826000665369068256311587089326007326981712240060065430709043486971327978732671065948773978754139223996900702548164961576143808920498966961491695727223139070514398892680664878150827093023916451394961013967000081112857771777746536623242071150925662912152059829589566901994427635842237063698305859982523952380304345844757707863135458669848098246727235631074402003367068152763156498408324527416429801112903343408330139953681276438334079649063631648817714623953556457001870597559061066990410123231428777804141968788343154448142840545595160970253796796818806447975149499305648646190082006348477724401614880426783210864440589931776514189485487809748482630943941453988750021350872595505534918892309401701060147747073036564885240778420129294619054287493380539591205025786786126311723210381548283637748052826382574025660531359122461781516979047854192863052336266166071894018618802739886422330408617285239428999038294232254430942067789069115879000583228886511436159956873630932319812636844738563839474466658464786590348643185497739631740172597094510887304570686955468072269389080637239815181531214671799849240264304164419901875413933700878424413193604117695967259127043496607281714148482385759352803161445076571324020514451359282672435332970708655345736085830162941138156812690613053040542047793881800073298711522800228164630777717341189900212873178990968091786073348812898234071788977733923689379180073093910129505485897478266702866508128962543259048150198190113994680758987037230645099480821776038770679870879645203545522165474925565)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [309521760131525981647944735,22717170371064847978428319687916578,111411969059,36750364272491254660134,4486062474621893674,4485992093530995764,297423793991231611942419519,111410461760,420055054040132,388084079814264776556428358,58491954872415863262519937797332810827,1355842481911385520668773078171358477073636,2416735833167969220525984201958,2466271562870555819464691694825,3109970156611273917578578935020,2416735833167969220525984201965,4594091650541370607,2416693515450629498009875528944,2466253434739132115593607134452,2466253434739384449129438297335,295002104780452762271759609,424454707363066,3495204576242580732,4522141853205544190,20690494356733272943512330990402816,261155133526665655663475969,24989077512599571790140749417954562,3477198968454855939,19960307793080851865634168985763076,3426735308124878348801060879623,771865216302344,309521760167585559623286027,309521760167585565529914638,37045548197671538113808,33797930334414243970322,696981374102783342633197795423551758417171,50021562328841630623733822239996337889475550646414901330754849,626987257901729299070417657963518440589491964158903699149316308280,295012141214655439283830073,20852832867771253379186870298230076,4630261200081403197,459410703171492704633404741,85080734133473633892297092431633595722,3441161349841501515,28189993903246584495437,1399368049224976891091596119113140261240144,3763624253738522702411987828049,170825918846739785573501334470865337684,170826244583572737736137037680347889000,272030152538201789321362805,51628966323581870428770791122884381050125451278818273095466458,769333011451739299950389210342932667079460520368848348,316485244110400273801642296700108821855477990953927899524033263608733846280040613530334690164046363957520346133446140,51629064436221195043871113197863996591914691625375983824715263]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 10482337980709829878704936301280316002296121247611096911375568268225550508743304894727523867986437036478459863393383932437007802201338839554486694752927466239390349291329477568913414213046872161518231403880824684053572685891551548864539567714069847531540990025283401161726282102062673816892583249534583875848364042243630574411008823339520422538803474434489400235859739013458695596463470679423999042486807756454160149308143743237783925805291299027449685929440947926497722126556947082681297965715433171632480511006102476618938368171779526510400432911129147604525428831962319320833646057784500061105175730518492312735558619937389203383497396201753059148145126991822412228932960339474746246835066941341780929641503350679760711413393357549558227457270087122991078037116273252674748170312597621598311739093907676637631784996191935059282828375409723420610433797989952431610769367317989971451454603840305131971776148228092880748174078220715751673489044050907394715420517902411604422816941531790726944440098035153451510790424137201081045091361026688245982249576155670395526757010705380351544535545276549500332010397656460445323117495796843183509586357967035981621747674719958743286346589560306972166330690863619595003734345953565707298919630829258679121013374445780106667833566112427280453019988731593545459091066451283384760761276353537873813128758290018835372997493091156716992786217719392672182992506927924070613624409207847595090029976157691555490405052757686615722082793107272848983506641769796007053437747930611724954498686376944224839979000973771859427331737419203133776493586894055333125956172786080234159341874875230637659992014162729203644079109152924001458289524134620411171688698703748953252202135115124367994309832881196207513360210724212901082839935927425029677947922534781116193284802660068076570633058280219276855801718333050823296719629621003211030682604709339575402591094398813237461207212329777392082973646535644320381269192067686133414796571512179720433107398461745589034544245291627355840874107566146883394830546913390462503889683428024037207691981251061510905018616548179455024658950748242092471934307657070479278481999451831620120145076210918180678000585181238725706353170317380483032508936581927781121372723089586742077728670459193487494790601703172928112908383861773813490238754427072819991917170930041526427016596997881687602744071318779477674194250088415583743582256107716471622817826569786948291952604575979507152521650069755104393158632129234568352890098862218860240128901512736464939063967000906342454121345504129809674029625940851767154128911361317430163377508916817317458858864579799899553930420928097429478692378026177701801484130947693657011761815946930788324522153151316944047455163953840798306298757281910120979233445984139714066619705946250493096498022380366455810192174973257309594686622000834760879217940226088024277057321483180290515228978223751881352443475083202265293851368501607620025203590524339782150071016330773000236769385340580570915599384167369638771129911461717876008455985390029813156860805428)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93912542658578092061746954537422752597282084503104,85080734143412217483144067690113285697,37931064005988006870595,37487801590909165715012,19797097640466065464010438124125767,3405066598230900296,58588048203174784417355,5174284731890825075647195575936380378104348241,631625222361400860412625312357990850510418,31731876996959236308564,10223443762676832818368135744798296,551988125056601,551978998251099,560818311544412,552017923554909,551988126105183,560818310430304,552017922440801,38655737442,2720490848776896101,265984933216461651157073512,3441066791841644138,2792548443888696941,2792548452478631536,4522135245129924209,4269685152476970612,4269872097102544501,4269911677911318134,4269872095491931767,4630221636186816120,4269924872050851449,4269924880103915130,229723062540984056469470843,297423793991205219368386172,261155133526670053709987453,261155133526670056931212926,222465965343991384744148607,261151591571659518334746240,538793985326722,538792911584900,538783247908486,538787542875784,393639659978378,3332778084201676429,3332782485469413008,393668919443089,393664624475794,3333057393710481043,3332927621004803734,3404994011135360664,3404862071351426713,3404994014357372572,3332782485469937309,3404848875600494239,309517479838120816289791650,309521907705489559727783587,309521020027724687729770151,3332804476238839466,3332927624226029228,3332927624226487983,3332782482248187569,3332804476239363762,3332927621541674677,3332927621541150391,3332927617783054010,3332927621542067901,3332804475701968576,3405128185646038721,3332804476239756996,3332927624225504967,3332927621004279498,3332927624226422477,543220754497230,543220755545807,4197862853926207185,4161693307070856915,4161693336330321620,19473411088911170134044271925542615,309521317409705596817260248,37783111678449780801241,297431763849446150641565402,309521317409705588227325659,280502669871779273676963548,310731423748648021931376351,310731423748639225838354146,35421513844136748564197,35420937486735316008679,4576185047927897832,37487801487529836527339,290177175949918905036095214,4215745300034666224,280497946928769688545804017,4215815705018679026,3909388385118863093,3909388382434508535,3909388381899210490,3909388385120829181,3909388381897637631,3909335605878341378,3909335602118278917,3909313611885723400,3909313615108521739,3909388378676412174,3909313615106948881,3909335605876375316,3909335605339504407,4630190857376513816,3909388385120894747,32025277278949947916061,3909562122722033438,4450046872281366303,4017688096197525280,3909388382436474659,262351071469149170661244708,2436560992923785840925771284262,3549056431244459816,2468130936211652395,4341929662417747757,4197862859295964975,4197618762345889586,3909335605341077299,3909309213839212342,3549021244724887353,4341982445418331963,3765328172625968957,302263924560206653369106240,309517775202445088764477249,227305210901750399536611138,295005056800169633320156995,295005647204097173703245636,280497946748621297888280389,21253189493394981175111,4630190855229030216,35421513947490841575242,3765328172626100043,297427631382417280946880332,297428514592096689406623568,297428516934245598341316433,268409573888082166671753042,302259497161586142177214291,2535591376155876604254878711638,309513052259431098070613847,309513052187373504032685912,229723652944902799149252441,262354761052225871796813662,223669134248026611789905763,35420937486729947168613,37487801487528225914728,295010370147111172987043689,295010370038993982719672170,2416724938666277152552957951852,146232118226278740906710126459894808430,921978452587281875455777336609733711131386484353843055,265987294922175630145372016,265991427100947726281359217,265991426992848141084934002,2535513995013696441138833276790,280497946928765282983100279,280496766157000580476977016,280497946928769681029611385,222468326815498380091080570,3585291937254784892,302263924956694953518251901,4215745327683518334,4143678937552437119,22876593072465030004610,268414002007485336626478979,302264220284744117965897604,265991427100947728428842885,37487801487529836658568,22286297262105250480011,37487225026767331508110,543190959210384,543181831356306,560817236557715,560817235509140,560817237671829,543220756660118,543190958161816,4630243625345499033,4450046854564626330,538792912633756,538793986375582,538787543924640,538793986899873,538793987555235,538792913158053,2720363305428074408,2720497445846663082,3441117392730275755,2720490857366831022,490422724476847,354083282632624,37928757881468377677748,393640733786038,4629973128035975095,4629964325499453370,4630261201156980667,4630230414831402941,4629973121592475584,4629973128034926531,4630230414830616517,4630261201156194246,4630261193638952904,4630261201155145674,4630120480041353163,4630120477893869516,4630120481115094989,4630230413755826127,295005647204097169408278480,295005647204066383082700753,309521317409670403855237074,4197854083873390547,4197618754828648406,4197618762344841177,4269924863460917210,37487999839428291084252,4341982445419249630,37487999839433661759456,4197862859296882658,4197788104585789411,4341991242586013669,4341991236142776295,4630230407313375209,4630230414829567979,4341859285082587117,4341982440048574447,4341982445417283569,4594162027876663283,4594162040761565173,4594162026265919479,4594091672016535545,4269929250501574651,4269929244058337277,4269929250500788223]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 115744423409093788184210003438574725252611085593856834469818030110298564538041379849012113850315075911866837741459831838719133495983269032507545715908256490574369806101391523777335823326717515230524757261361024796091477363712577175988413241563603256334749174364804524262873081375860963404163915447867914356836405606862314620570980862155386820220383937151475100495907861399081678945812030813983216635679038238838957276967767710876515133514858423506619276133878893707737200143048288994186924041095150731361328086185615513170002631259228289140190232413322478221276188362308763574590489727056201681259002276135167022850049812659434058530816098839249518392107086855499871477869625310445109984596066745551984843148377814570498942905179497026627193581744925833774998251327436034364045452643120887204917180130028127430883585764650070256327853663946678372162120049258665961934346687378289114698914184259036007746387505956533375117046160036922425778667868083115520910666499575271146353323180984740842008557694184177532584532531241445212556759073636463419338886569017315193213853336072471204073567765983123964293795217437194198210969481066792825969006236876914718692727864748237391757096796377500266641514612694320252698159310901401116153109165417542518621940771762757927719648191274974949556445279758108494253517010116101105127990895215730720460125873944468450481365636227849533702063471000212524682976761006520586690143782751803373391473212867307695682532600933565794437932803571293116527668914776704665598260453947222257402780972866686844019124317979280414719282775524544750250889439783812037342908020699148623851510328549782065658850051797716427402472186777350701488561081546132351015543623192338902361851254025092937639780583511591838287909745635463067647379205078740605071155000008255628108075514702843617164205299706456368401467228323000606333472687539925254344463057711057398897001359449553929619550568260048544911122284533823174409176048968689883018152757655037507358799582325930869986283683403233936800483817695316264177130976800476851646440997420644870008017977378757603806922508567923090181003572744181449619500976012280949680316603250019425963842251174267754790306204969587577679196656124154493891637897342755163123459640859381144505320447371543384880722821508712857810433289667891576548394953832190447818239199067413601711579773507027532070286181176963229067328263360000262908323397001943333869128893874420911116654447398440167313503104497036825312433224611088404184473859420716487429054978453805254369369362697841597308388517596818175759602428636644858043427119402863499613949347750295246733107942466206766814069807616447739394378170896902645232105574852284041869106175190872387597837450447143089329044446810290714396654104257643777493481672456461274594073978026270523750821403547845769050630646187934166315721969785786189406272990505259257666313069761079091308493017258298690439540558816597029990168078594685731317181929518438750317700620847139162616665939942933543568978780358034391144547882817463394510998276751344647592081663305974293839467282611245608467863472343304642419025618574753894844765454881067789854473812099203669879435183611002671828926214286237368038305706754835131886317952113176014227196121707168561000922987151268693939498597933431132697703662138519742389790010798396813351027903484958821996558661944886001751501052879527861889668348226989913083336591643026154115019252170912987538051343893086125958794333011468994737211510845251275111182824186707188850276413269684600117395950739512237300798781788013014842443245978439324109447017076301795264908264472503316144440796748643470668138954270524465703321387254616006091096047406035289452987423965237894994069032)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [4449976490114367488,4197744124655583233,3008763006370988035,3188915809838972932,3549056431244591111,295009779743183624014020616,32470161110855148257291,295010370147111160102141964,309517775202462693835423757,309517479982482315373723662,309517775130387494726549519,268414002115584923433713680,17850659863081540034744737921220628,4143749314887598101,21253117435799869374487,21253117435799868850201,228496573277049315358851102,228505427822304281140052003,228505427714204695943626792,212691814095047421673155709542990495786,3404994014357569581,3404994012746760239,3404994014356586546,3404862071350640693,3404862069740027958,3404994012745973817,354068514881595,354068514750525,354068516061246,354050261139520,354059924815938,490425408831555,354059924947012,2972595670350053447,2972734221700448329,4269845698623717450,2972668251002781772,2972668251002388558,2972734221700055120,4089701713528897617,4197854075283456082,3188867411731562580,2612389060799119446,2612389069389054040,2612397866555949146,4017421998009040989,4017527552736051296,4017527551125307490,4017527552735920229,490433461895270,2436561007091750048834761015402,3440890868370456683,3441066791841513581,261151591535423987359957104,2535528502124990996161800454259,3332804475702493302,2139382853850444941248200196217,2468265076630241403,3332804472480743550,464018068881536,464018068947074,162183665472048026639979843918360133764,464046254801029,2792429696632897671,2792548452479615114,2792555049548398732,2792555049549381774,464033369899151,464016995139729,2720497454437580947,3549129003307253909,3549265342749098135,3549128999012024473,4197788097068679322,3549265338453737628,3549128999011893406,2139398569886136096588896682143,464046254604448,464033369702561,464046254669986,464033369768099,3405062204747038884,2612397881856770213,2792555064043913383,2792555064044896425,1328608593064942110829869260922326608527534,295010370147111160102142127,2535528505667036074292213465266,149920969902723888268984501,297427630913880183925653688,297427630913871382463135931,170824621822409535507027457477681889470,61872926585610347866525737418676356133924961995331589521424576,261155133526665655663476929,2179001769039914213052313911491,2178967920002462726974436425926,2179035611435654968721470832839,2139353836087882386913431929035,27748544996928303738858237084254413,146232605360635959860989844561109598419,297429992673582371052732630,265995560072326953523888344,2179011440445588301401633341660,2416724949292538564706288025823,17850659834065548377613873317822691,2535603467923370332536278237414,2535596210826047399623550189800,3495186971437514985,1399403277824050314019867230001373285466350,4269685152476971249,20771534834449354550495871637274868,2089865250507854064405141799159,2535596210824948270608908468472,379639750655021936089678073,157531367486805656345373119959342956795,265995560072326953523888381,297429992097121618748260608,2535567187750336002755335045381,265985523782358233319883016,2179028366293011051304884846860,4269685152476971279,157528771635556957220742196541171089684,3549056431244460310,2416681420879068305611409506583,4521886712549196056,2535523661107591056144028549405,1822462948467150122063806480673,20771366469758272999119128709972261,2416724952244017590109391307048,309521021757150925104628011,146230008974551214401218438407354466608,309521021757150927789965619,215202078700186126426980662,1822462948466429502142962090298,309512165590534127604744512,2535567185979880917240222859588,2535598632218290346207700861256,18824255123629196390277990130663755,309521315175629869766951247,295010370147080373776564560,2416674169685748320179273351507,162183666145593806471013618402884600150,261155133526670056931213655,20852832853263405025387068563538265,390028776030971005298601444602936469305987667207415944282559365475,265995558955381470989533542,2416724942208124136079227240809,20284271680684641729527246727594348,36455035966006457942382,157531367645320014683472031360333824368,3387266302098278714205171073394,2416674169685748197033971171701,24989800546962917627569202845860222,265982129275274273972175233,6302382014662566931640207066522772163902247858790628344199,302264220284638547669565833,1624356267322270180617703276942,295010369786686834901402000,295010369786686833827660178,265985522881638309456396694,2416724942208124136079227240857,11151712112845178470725480090967668301411008922,222464193483646423903519135,1822441187801892629188895850915,265985523512272001270956453,2178953407874248184290788262313,20609364645776032742297244255601067,309522645683343297747829164,2178919554999639778895273410994,20609344902811128910982979662397877,3495186971437646262,163513948925744749805814963307097702844,28632319499235529212350,3109892780635281023997754360256,20609364684466381912979377129996739,157531367645320014683472031360333824453,19797870089660037771943238157124040,51628868243873102535237792161215576157964200319798189189415409,51628868243873102535237792161296864261166316141203652023599610,26947612868415158023056809208074445788238188836385923905809164855547707903]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 14044081632330963008292917983065737829038170029628742357906735670455426886989890188392832756939486432281256786752939552310024874797607652730602128133188718457684477950306118232727621954966329436921096921325039997683702464739838613863547267549920801137225561087842968575074828419550258617122871220540977812078256902542933434406075787605925618305106908753922387376085314968092411498909272899010814544954222246230241870853016219033799715047519692352740533905695413908491551749469080018726951387828436154885469697353522108128403835973485412203050407969907538213075638676555449603012294778859068648674134249024461828985678872520907505422942647946348329363647399419677412263486972467085035106758911457977294479257923351602408890122157414766150325201626127292178283977450411449736178691071021764805351586373596924815402290865675141679000962709731336511994404617627840827159912402187450472842396777620473867244667433632468053165037791211077666773912416373620047499017952514052366695528903657921430696922275225880997209064653528956822482203747959070442580737548211425586617997343127034798517271483958807958509382950846028189714589597236567157361244496589971465693273904293440364137831711148200604562119458435249744534467672337839183666571801364951607621719969369256073040366328423558490919891820998649788576130280014855190740520827910720085104887085190758235654951424063538740435465947030601585409311737495521741861953351364309175852299401713052058759172451660117850064304567960341934182010697194483323388119118328246356005125453761111381309866160097275373955971397118974073476971677234584888378980898122768467986944816989267720686422333828350342082945772029283269973240350066607140238976930856493708489127245834574424609872713526273175229081182574044334572443700410246878811629197297725673988064601404840966445264962257664600216713800820429592724982391080928368034654290719855748414686582924722972765712881527321682335418681619864108179382467274969765928776492481994632700588062695867855463376886414446947514124775141744961731542517941216374663732797362887220325975866946113107650405830362730393382572766815319557754804530242355532943159699087977666656306865788818221213978998892518925038657120073461011487867324809873978424271006593790170627859917821791904823451584096695345209563827134305395684186879554959426896003889000704585757172727692167478629330750263605088326976753148640970491272710307797691941605757632302217056801379134860653177638362593706919053688371232894551365076976775464723895264436257563570511682770301682405983094370490932866083446648359653552542977671538546821426297150181745228133713428920718053674028890781536055834739474032734640557201709308156569239481900690043734804896738621839700332620683245229982380154027161757613932215463223704345215773458758186076121056373150917056501347385264934910238277186841916604269050795307651401890369213105695270966163130366561404914933487891418647596273535983969686112159513910265916694414140652790674742782933206608693474329297906013247031783149741949388645272854977363749840646193871229870521960826871948015850249965792005104440229266878152748988415271604929173012780043213545680094600677933589475366124524244526596284296385208880872120117960040651498690197063655745272104364255129815977795987521063478698904345990863574391692481017762756596897589751363426494472177145501062882903912556826560926425864028042588377931838453815542157352689136961237218608357313587539463759619132283427326)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [10571751116407766437264854923785702870258205202,139217398074625611017680020478650383408032704905758,19229903257670248105896637002859040,3404994010866926113,309521315175629875673580069,309521021180690181393105448,37045259718771126125099,178933714176238056809185840,2416674169685748328975366505011,19229903257670248105896638882136631,162185045389065771745013109322405265978,3801394362704347707,265994674376409836332663357,229723652836627264710787647,28188804814406493585984,93912051557606347446151388588810192786141775282753,178938879895126626464973384,37930595356719589769803,2535567187750768374711600235089,4017630898506547796,2535567187751218787452505571929,769327526359911198278872224835925744899669792184222301,12692512971774623498850,3723947306567198486912553468523,22717160450616915853605900854641261,265985523061839476136755822,265985523061839476136755823,280494994891047207565017714,696981374021465526447269196410940669346420,27747505066844585657975383475929717,178938879895153008301589115,37781093810695121945212,297413462301160506066223742,20609305285107522151037529075499651,124970879051626277498942466249658773002821692965510,287123632921345234632557280014118961802,37488053876026750943884,33502061785120227574414,2416712860034342471191099097743,309512756606876441392726677,2297882698436727616492623119000,28042366006442390667930,32765381086824289354396,28189219284110676771486,3773396000105287877533650174623,3495186971437449889,2446450022510815960198443975348,2297896000753967145168034611897,29075293457424326673110,10571816498480589433640031340463175347926745826,84774410290262648198470808492404790868283577615097,709462595629490103547210531079544149465907439001158529,2476146072062527530556273312674,5811917583396782759466067011858191093798376345657687688158,44195627026236239023639821294570371080240132505026004800816120,4450084260240114682,215210638637941476102521853,2416674169685748328976977904638,249910847014128758994992694379691164671]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 122221136323323165421416506234721498763415641807608398527623613450163580051354753742612198881028745264885646705952437060389031654341336745792225719152824422322349715025562299165434767219714581595584830656114231626260488668614313645987700696502171083205681802423186460441245211084361007124527944551276350901744072558874621488828599709978763787547000136952706441039865893612158839715293352459400751798984029048298307153153142264529092809172502734526942009121224425813353275243601894996513418462432395179773375974126205746020564793911848692799785015329851675482952393607745575316154505855486251800121515416412492879717849239776418083308574579197880050860369902054663253918869386734572286632147921861527711761126991813011032315744131739168289930973267862398301874434770327725245030035641422449883225105893387635618608751349941384739548979104676764216276479886598702958499875896586781185997896979691669424353793271992754313377118270869832439377104629017431307411322353152502143903278835291959119319449855669350010619824152974495779874547197208049203984236763715974251904229445218882630692322629660475787435789166024281916300926731305488570919630137562456447546706188586070282822049474398675027587648433254373142359333212070449766203882668481620060665463683734904022066867622506761201212581762252727349425704520234106742138000669167630672800621232754955707073396863980425180942283004675055644724318936218817807729596220858538718755266186214330871207988030932608807118539617020473804511763778403216612415547484182052304277898641156007234553168139244187618864412567080961349532559901046975005927862092595696239907046057896118499219100046143884534953151842372707566202052197591353402387947148469491556091156749935264375522679465663744158203853154241242345131028456418846799693962016422375710442193183078947643003283194046941049141011086268207216918889808838036331547857218534575511894039100654173200478248376181172857147918368176342201814094861679919129656680484779931137639751125837287524997211110477416986360257817640373952160521647926990817839357685252628807874229610783038315541007478243691275576116029938578375268889016530281769323834709269553593491176185323614693969405722116037604886926846292839853847699775074955519534922795122364635112109248472273523264293474121217123997302961862332066596670329863922097356914179664326504510007303561688974559351901337685469143084700424546053726859725368747411305063878914660841887591008969419560215171984136616817295723320181140519268787398649818228183404799546707617055521036484331830362365154882204704282434164899308579974061224963634890792833593683985555249780459367825146528102365359633529341229934628815345370319717833262657984870315085642611885489384968081745051614504668167053375619880664723314277985888998736124879435915928201217714917824285897040967053798467186254622866471892587495466423301041087162237942441910691714219525691810064087766272208848578337521010401347156192047620416618650176236493128001775216891061449470506437680)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1951215968469362980620376622131,10571816498480589433640031340463155556717446198,23041778062451322736520375950689336,3773396000105323967912179680313,5575845164728878472368030186558114099866551356,4215815705823986749,1023740614792541496585459674310650978398727780851401796,2179001770810855696118441722949,642515589602803595958676154051202298627143,3109834742603074130724181066825,2535609513437371627699254805578,4100204916478988746560422626390,18300899646328599659607,206039913505679740117301949739347788889,9817835181057098257368820416791642,309503311171333766800884924,10571767497815777228512728679786758765923943622,2792506679895147720,3733767402735228284338795857097,27747534806420633693637208460543180,295010370146974804017300685,265985522989773086005019855,1584742185475202493830461670608,1584742189164767547331895411923,2416681425306701300229326783797,21843124945411532178747,295002104780443966178608445,2535530923518675481674130933056,20771069296448555833488975456814402,146232605598349468854793502097851434310,10571767497815777198802167736937632168344962498,664308283810711198603814854661667377956305,10571767497815777426583134965447602749783819737,229723062540948864044320218,1822441188097977388658890393051,1822429098544128881234713265629,709459307250539288424101639670877397215611059612468735]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 96429112044211765689521490081271275249245062390153232906264984829781000541716250986127201554313848684134777432695481481176465667124344371590305184999188806768453207976804813359140856014585792023744202670330283347373998419870593876379878677986180526345825127834569771805722395615108387733726921719673827928566993624849507898612937320257280787601892753755753370881324722915137674361691435921833824124705800127980943929870161156673775606853434198371243509471428047823957607145504517587015130352348963681013659479979683515970520349882673826150004576109019781516310553720239271771850049434050038955645573647537307003238921999906093417269944800122661968328922286998202130248269498119186911140218004408106075126809997624018101450166364481307780636236957455184643758493219730784090996932626884998972665438359630077971394440129809753271754423507479959551103303533647429777830517364585091182771886635353431673879578291596318294327959346220125717980923910334113497778343124742271874657260672042521536108856584836861652129821811885723673076926923698823078772355304347891804282751836414194596397724907176122290817391517019440538271702949677064218348399801965852416895688279928026783679594269683195870905040103741362822818182902398796635474117827158164232694412827974929462020038134896851021745006081265079975315108401008283723012967940757194756970471010744833773452549538288526786898256523213682295393635982353198973195371886003418588507984972491161680542135778990216469804776890014225185940047007484416029413735973295373622964570368179967236950831721294672727941119916857689669692067779013755928515325871915410590963659375212393638119255841065317865132942148100913526198702046339612884713658508685162370649589240591112489413729584652778096104099158828522798652507850205558778523447855555056327805227921959277376853828652586667456361407159528941477070626135165636203025391486106238459974053628548355818501362373433952201162010603419244915955067191742076344284558160717605736048449093961867749693992342776760961254873873428390200126450435759539794624513109049820642360837015504397200493348124955240389546661221800322418143059289287089163487575155193131727566349462219583650034995850838510824555470813803664621346475023465087072646865491387420750299814842418326426676829003531724504609424814824844591938604549032896502645799403249257199255688907405963295900436550139398078838901175727368651504744452955529416542730163455037673440109742111807125500098851718490018660303937971080597860054553882697997904529944846650818899626251048439543100429134351684084764799525240606814715633488071281509488454756704203526080876433890423450007234832233488130397755349591823572538832712023691790672346073642202319829058877168514581115826403936998801525308590003589950325936744953513357784841693099791817537418423796677305496875954980445494042313384681433698598553809916734371668161089958356618265004344077592644916543517417387992005085327542407628759915707715726869884)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [309521021757150925105153538,4143749315692905987,86603919342106845352224151239655238736335506032167,2178953407874248184290788787752,17849986347531938311318042020038194,2178967920002462581837290948147,664309612308520435584188337802003962611254,28040672415461680236088,20771623995149503046779576576525883,6032549017178024976165322476548510617326929265567571166786,94768252483,1361292982524947149115830009910403412936265,186106929581523758402573218820060300995,91354424100679252140548777948464293079936088327879,2416724951358573878971525252808,146232118226246098433841003377464362698,4017630907097401038,170161792250701155472746785191650641615,2535530923518675481693727508176,696981371668507914212095915235015677462229,163514841322064001615516551476487964374,2139382853850445070999162210007,37782823236932497721050,3763488852275514107713965410012,25962752021863400147130722219247325,2416674167323700242480461268702,30831609948281637554406056628209376,30506576346283102458340553564767973,30830500685095894653653886359226087,37487999839433660843753,2486006060275144587575896655598,3138925056693471414400011846984430323151762318445977192181,22717259502745167768594296716543735,3801394362704545532,1393962748367944823681603060658188881905406,2416681425306701221066100590335,22717259502747676525808113498769159,2079976237303190224973930972936,7359926561341672933231060245731904226948957965,3763492480380868275941022287631,2535591376155047845165344507665,30505942512520507444177025663026963,2139413080537926478279543113492,17849986318515505103335697162749718,4197792511221352215,295005056547748127702664985,22717170354137377494408116400965402,85080734143412213646149192186953713436,2436561008569111050924265916189,3763492480380868275941022287649,14274164812679692732877399520326077759037425445,89162171693687548149827453110606117778896561915688,2535567196015630295673858180907,265985523061852670276159279,3723878398533872664338930386737,9813400563724744073316776087527656966778144564,12397509179584054871864,631626554104672956725024976554438179833658,3179140042727829389192522024766,295010370147080357133567807,295005055827295342827358018,3109815400527848093798171068231,100366287880393009626209455229402793800,17850659761525867346280377696798539,25152079655011275426918013111945041,483588923893469157390239570,78431835410090621938130685643658676052,170161792567652491156031874076752201557,846632006993750,696959438189514033754775124410219773970279,696978715159825769382768609779421071460200,295005646555306118412519274,105504229227,23041728526713207425733950033250166,222465965307826231103473529,696962762476705602483554040788497892034431,2139382853850444910465632716676,2178967919116586591105359693703,26936109645077966913049243974780808,10223443762676832205735637024917387,10223443762669895779614957834356620,22876502848731018577805,658865096222756303902982649870326611199886,309521021829358071516579727,170160656435744005803446789166794590097,25151049593384300097446884882040722,92816550284112919089718810445325137828135089489815,1366656405560674075246186033332935849625503,2545503361459618122887234996129,85077650652576841964038427477195671460,37488053876033194182566,309521021829358071516579751,2416686261009979679581725673384,295005646555328109182863273,1361291652972670530093677919783362540226474,696978715159736605054367635849205708015532,295005647204031173477681069,295005646555306118413043630,25962752021863252501098548272351151,222468621566915249094477747,302259201581102276361799604,309503310144506451200985013,59179425048991498454967,166171349855642718747077261668211640250,2416720111080502885773590808507,3426735308124878359796177094588,1197892304494655181919595465855528908638185,5811881654203720422177583493451034674242376291821900711928,9574198631861074344024187029112825,10385554469774746913759484200142845,528178720475374563428068170183509040318463]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 522515386473196109334120576650695862940580712267055849821401471232195471203377745925032521838350378653489915312601354804414394571183104321433079445399298508478580377704584691268846438228900720779573952461090651560660741933019147907468677911732871618126019917936871544009612474008982012091255694372792727220389912754952640166279500172191306202136947532510233512415795714949493661068231946181981680407331971325033569231854337854376920891757364571191420508546544901999252812508564506658434161053775750571553371777491185432724896748774621416315148446740860956972629545621496032075539449297220754697786538858454771066904140936431010647101684910992217903470740692336147336939789305500518069854320800541286644832553553603717498604014364423172580096500696256067180000218233844860000424688683515811932165271225273498346991746974641510408822049834781181147640868546539344848282648066950011001003968269705977933641133333431307213000183113947587102905730229422658334139363682825865368328612133996290938770633693825317758112531488244659215060731093752696035449313522990077536400975014457852152005650903095466596926807494864735819287864501770877790246200336228588705268759389696540019163495914824606595251260615142196645471749437244913635566293855270914147275949541970698351841004721141945889267474226891560232908238229541205806525577082557915521380441211448004130670747562192203400080854473364681399914536429085705004710423115895756324299655540297436982272589110344392557674934689573099562465050483503063865222758224509235011069752127699124730374116722482743656563907508655140415337057461728200042688115720161175290734353145588107825702074595047560076553595009554804548417059935332086913414752937783538777322555652280576019098041989489244860332017714105964206067715493160568465936473482682475435377265312868817500461728301239553322537317524367260777328246909959071659246377682102765883801089953174566914041213455625583246462794816327125156775624343971768685867233677032594731749746436388341274111259087258226505046609484618667280260523472483334279606681869145888255611556036828702138196058184992393189013082917192889996063647795031981091604435047009329263242176661833658712998324075302487162500486800600169931924827413545678582330195389878852619317613727349671669379396004674992263336000597624377138366689733153803246288172910470678573959443924936086437615185821981818096230749623847688113553834203373538668284244412235719887069951269547822324350715270069259716980459113552529069468072367555610993672064605193718831807293607190442079576854043976103508142427077836045027015663217662532494761377138804030566680312258268306784521509933595064989439172885062924347109824318818890623626690588528544801616837666457920353908928451679704704395068060955443383753018201896909417427131175598142190618929077752406975348953458447491274171095053718660814620874748788377059632477506235692719825004035926929427522623301432127476979778948530385881695704027827373867495649026062283737382060798075325397310911616217905992898396866814107981040132525038088055457952620824607272313571095408659720004679950761808760824479338409158807511064598917793222118262005423641128320539560444725164925902132435720630111206381223206738746814056549625376979842235662086247280049356258991992382350472658600755871091947493426511814361471337159318441894506312258572717040900008198870792)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [19797266032951667247327288027269194,12251744126024537289865900541790334,20609404303383342395664284370323623,19797097595730939549269166528415946,265995559820072599444670680,265995558955293506300823769,261149819278920614754928898,261155132878085717344602423,20284846164660239535033371198179657,149920232014939937865320823,286533720220441415450020237,19229903257670248105896642640005628,21253189504389023058431]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 190075120949714615227173683164801465385059894531218170388049090956510789097388335319702762859389360695652937367707454050550407014154049062997329642401212708153236474869238440392977138976456957228362610573836798847421898469680590853106207563032629699786030371610850652771717052948648411187064489083090353709171123680333564124007068424493231024739291222444637371780984799963344570147528470899397986260696073286114191441178264673176180352095745304196924837431164880755780818533510178004680984937869981366625865171158246043989019287926750046107433852286308670250572135625787926319857335037713493936166675306913618814446145790012844622347592703306568657643293404198798092752195982900726991815641003642157159711299739891565358160882831807922648330497878227388164145590993700136725439469883733025381213633745850442682886677525277263698320582254867318162724785058705149322721466048790299964201921080291296504444357364582286990451613176666426838996511803064910811628529159559008944589314887904544770420277581725571514812039340414390245257417199948256616741335685230300514986463747913432891699383259818119976009989403235194037177462812556083225270151962542960639714468100606155865225127965740625165173536201227433537552909988390539693726208384505593705238877558541178445934477360455562056147140394885978738087863133605610727252863406278156651614315804571572792221335325963230432373936426916175916376802875743447655645904034648277699417799313641395199803421091768495948128643982111125864366056604477852784261152454946933012397959171114816099998107818882425396760033217591991040197592290349779648281628392607837964167976781009537271536379286789422123170667405597508769237416875521510756620911152657034208187201719209086627916595847155399918021310207405600962045106158886610910888173971582881736530882993672978009707819715972568752702913284235899742464925185626426844474841487885812381580989053790811095475835132926057815026809367360641390721764679579424642149549529838393533547448885255843597684606891980908604224600532795430700971135519045100711342939179854837987196829185082649243885806066369899082765546884849060363487369560648200678411556218679852786535361851218606474285285323810871416197657203847018145182825061659227376458797614037305418973879162579787620796558453933977957288559797726182699605523671997849630608137579929625537580443105690458801791683279975818185121228258178771954773904765086326489719390527668164878571082419444104091527979554881980358309662311574951235372130415765222152879372976456547502862876414101945277819388387959327297400950394300529948408193312253383569822433173777264517068594670693437859674322155907261878600609668307306199614967180478740669020514168574495238896070502472379364847146537527562144086166144928955275537223703912948835029985054237522271171073189267664836478793662819833426137250137632858002503082339120089672105619957569970628086907081765583302730752495834647700706208)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2540331475619596800,33503286764202227288579,21252378744308864076296,37782246776188785281545,32762966897912428907018,31878207808685253282315,27155841325824199051788,454574557099129827499985421,309521021829087574742714894,19797810808782992836812657467738639,413484656017843092335610385,146227087960911232951186643958461385234,215213000686032372276021779,2416724951358573900961757809172,1485706985874363102371611691541,309522644602202283405167126,149920969884702892421827101,261148048643691121528818206,297431761831569602573519391,309521315175594685394340384,222464489568375107572484641,2535603464379866000166203836962,295010367985055658996058659,295005056259651892774619684,19797810726572642325618954242640427,222464193483615637577943596,178935779851259950052297261,10571816502470139402678314912853579884676794926,1634259787636913554770772118063,418302649899564488285145648,261154395440589170500323889,2773090875319447709643302390322,3050424500902070359214671940147,3387150241382564847277877021236,2812717046425161880693453146677,2515784336560472206402930362934,3763488852275243858746142018103,3070322223512118582387451677240,20852614968550833735574727190399545,19229903306035250748647968203229754,7552847483595013167300505055990766129629457901528740940348,22718131052432099414376613625416253,35049271596843900567822913788201534,85080734143412217483360249268320094783,62480856071776939824895220023915399744,20771623986683922914038688771099201,166172972904030987798201477470535436867,170161468306592782294672906401535380036,81092481971254935984397990439313689157,2069063023484309971925847913134083127790152,1742451759360314054306323183633554145069641,124968336766667663157404739353291799059753534114378,769333742024239127397485897203254188401755143867222603,37782318835974060821072,2179035624275579635935971920470,862025169783383,870821262805592,60212442717119233346138,4139818997736120915357194603099,114094951004,114095868509,112484797022,115170200161,116241910370,116242893411,116243090020,4288321017234252665027930901094,881816379083368,60358935634250901375594,265985523494198235040991852,379616137759744881664641645,374779844185476006260034159,413466946621105970512448112,1267801729533547834463727798898,2178953399609350168551149685364,901325534739433201659852671606,2178989671221185655926212676216,2347330178768181741317369809530,20284846123552480870382652964358780,10385554468565378372295882089351806,83086567591538085342769798805047396992,1862211212230328229924356764799902126066306,83750451303830476575776355131068664452,10385455401926031656809066318842502,17842458267687227871130036268363132378767116935,2179028365407495251774306798217,295009779743078053717396106,295005647204031174551423627,295005056259504555800021645,20284846164660238958502250151561870,3801312996427975332,295010370146974805091044016,85080734083962077393206283680437258929,4522141853204433587,20771366469763586093784319767890615,2178953407874068040299250993848,20771326773465927630137472890718912,2179001770810855577367427828453,3070233958939589835101693496040,2179005401720619421703330483064,86603785145615082732816507750981233932283879541628,20771366431072646699419799560932262,8600751951927558101852320914623399,401547308079339019516811570182909046361662048015605484599484763077,86603785145615082732816507750981233932281999805393,390028774510651616024128513884809526054851672840613697549826313170,4090272377960015769601094831064,13738435137918034394097399089925059093123976159,265995558955328692820528096,2178953407874248210682827394018,153709311253218385886989538344319945143209229387196247229873456575749858390727739040749365654176150359429986530045074395499751163606359165951]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 3426134817842658016462451409700295004391709291849674713052363711413243226931440722913069007909217471546372401881191840678064700950894625337712896640443501445349615023233423650143779853650073322994733417671390323051975244348748122726610117176180287247255389021915179621552941708503909129372787954321010486661097697073047653151246335425086241363883026118846204622826945936623570853739557062092409666340096114557749640327696766041735593373378879237200638258149245988563014395226793845064927447241811578242181637309644526842639784003958905613347484939583135895369873994472901723543464603368144432351344321406648762491945690639989913387081554558941797683529911484588673937102999374278868123978160498721498569464928064119260460181637176868571298158381153481871235556225445637094751758675137482196633808423973285919696175038703454377624675905012011563894677577983896247568899894255427307632298729552667694041702314056072343073145317988702757874256712161491093305225248890685759895988216323853219376366350838648905297326950625513717311167116408552163290170157880161532141389560056702178584071448445646786272175199608080310153502022338889615832729378082408930074382250083850586895379696010949281182914302201104147020817528059604285638505982316982109214649523946431069573272166769888557639051119627513149772282695654838449777191432832443194160824183130654671327534375095256263757565436417144815187232315417124094063133306039354168835882847129528776612592181656441435731352694740177124272852553800234887539231163076035030463584186340958980394538644801838296656426521771842522217424900187464195512168977430555935465129084435745647766641923849587156908782063012671007612957225894480920881452846450939417563928839006282097064464859735693081746962798312346024639441274120136330369605552981002988409027124745425206197971293690205847879696896225870960120219802437298461092062865784290982406997395026751708731836349107982648521643016574018846050067757257804320433999146556063931747835065076389136714282805863534851039900163673306823954337218077575037960491810175735313597479972960694167195312840891377614072851866656201966688389051042025775299735774431032032301838722793543664452453168052362294550393217091150971145241893316256046744738104202336391811406911960193406861740986235831293119941976930695438584619104021446222765459451524870377783900396978597155467231721129907328864065735900050594926130343049406558144368043806393393878437791875764903722798029341142070789105522738797733396793133428802774265120276885544329211520936735483883260855030990444472989230340907521820822791205804779776630274560429861746190714169329725544141200566577395509298893744614240732286902091088793305570126430371039717714253372925937844612422311758010547153941673142847237741714658711239520005986807113221457390056125388667718347825457030406516047236711459292961118142490877616053620478498501615661982129816817586244590911343055965003951530365663305134729899197992769123214358921155159131699860459301513314484884627826229064917192461020622388878804625502158288910233019768387563585148156940412843126808310056072756771633770054083345414664123684062065212284112449046352299437463941255272902563442118712642526744942026521987244400101833446393977938360984247241446505766049191419271968085415717163244824624744906868)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [83084620183086344623700064286264020015,25962752021863400093065534578936898,1290496962452159540505632610117808043773162,766334374218286082132066506899863302813284007083953394,2535596196067048590888668548343,1709662362672979074566373262137031475612923,295005056259517751550954748,63075408113381633817987511030235684632210406739762138845433093,588077057359960821147004022055714559380744,20771366469760043904591002621365517,766340586492470574312293241809088356792976267187735828,22717160450616915853605901928549665,309516887957052179474566435,709458207912900539143408482548555002134158751260659010,1524526820047878189916588846318424259611974,22717170354137377278219939782118734,390028774510654609910946253650574367800722661201981428656270921039,17525824324228651537602996863782235,17525497508058280197214824762723683,5811881639222481216649509684472224449097565632032932646265,2816373026918513725708981510703449215931749298070780117244217436211791664352513469,22717170371062338788862342681873855,309508622806808479403756992,2515780699451071235005661597122,170161873826007658285323659568213151174,1465867301296972209411425357260,3451263202169792560301006505816118247241078321936489916653288983121382,22717170333581948995956502438759911,3195115720791478744767405333115464297791363600987343368422398370958847]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 64428456396090095960845958028369149741537281660524348450182923049945001720371581462192495481127238573890721277249928246011410819856851042350730740206159338514110771148363595804057566685482587368131973474446436431626937224780844113297822239899265792243528827092534952696095678913690638479501007258471116985868207280783364050111058048624091289382738081714907876129774148839116627521640007506809252312787262475062337162414872990087965317396596716563237079634381446293412442625246444844062678469774811782018685926374967538230357030636079602841845961026127522122276869538447528549190138378387483640672611357257322206540390979466527717860964581664178729510728982057917035360425417808816395752933141631569750901130770796131425340855929288695221760498474708449338465353752171944748574971688169297558767173158636914757385083059657589768023140567252532582200405486713157056721426436203961465689354166260068603547846041829304805058985484834610570394664350742596361037626108331341777965304614787197906921603277712999722178430186714632856437615378546619530625751994129235665616108328106925494847719162140271648527646225016494276020640245591113782183987319234605692259168179475835282949180669193808213663876303782455034695812515020564370968846607666684463766726854788861605622313720756158978609810548959158290755134834195288934829072195724673818707562990108586414144521568251052320867376977491675561810591058004372860818134204972527646825832029553881642645192428175458096289341426575128259250674601026590024245770504817822682413644547207456202320380178827622814584557623047174684033190212427820691159737256764039876653424163869521495490021024295358197538472057330688855094353964117019759718340054788661208739715334012320199661500581500497906245476517433345360997943103933612184289854546134186326815642610142955733318785789880632330914286997101168477102507052825431202410193623491296920485110043693793610566067650356900962295554555540958669407215129620349919598550421027953731770301149646319159377529379778768279133830519821425807379157374269157598498719807343046817871460712901269239528499653669677326906950245494322080225371227746796133869301396883984760919040970930671032112853862428800402518528987837714403573532313705353831149780949678716796856650406979835131426396540665561085365559336896322765013127005143447501264976707962858051295465682496231043199691781478608569488305165577266210645341852593152336543395074237172719060461845656604096117031203546943961111283646234303757981949102342189990338863531867283530853629005594745978799174135227722416068433924992629545491289827167223696010804796892656680421267962651101079571125068698495531640780955420760391097592109949368764094783901883060151084443142181811069528139338784111360411174031117535029722183332304461107204456619288809838384802573226400371732283648573003737950204143657767281992729373724486482670990003953700357166942668261)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [309502720497221039396015805,10571751116408090955833023117381648901821353685,298640688876356866988986070,2931723701008756825878784397015,265990098719082874792464098,10571751116408090955833023117381648903700926218,113277795898372968583556878438060402827587872411405,10571751116408091153908266434540592101768744746,658865096222756303902982595820532670975788,1393951442951841288596971448239113309540146,86603785145615081110184125377590467836710008672082,44194719848739518858016793388287473156600132828177383012749162,51427829297926911120017359270402126952901867957362559617224617,13827104543993148067931971391962474894005391276,11415460121059546412497697490534324081732311371016085992370542112325593802855252084326093614632887,146228061744382194401788061993392820153,421295773272375520294133419670534429850318418404666878225694904273,113271640424410478407838523275416521471926521581522,121361259205968360409770062786989109502388249396881364426832307417365467821587902923329514,7945252647162496189372210056074882011225723515574071898210948187823488109587839332701348521493383040832688127]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 14168319511303696704194412227346785389886287452670774487109968092537709168560848263700518107009225139087731543855477826776136883866243489201943560565922209101785661854205045316490302174460136701380543143827793972104302445969882349985420166868715666815255980023304207401655291580092923356952894220115835009204598766602288923354495815240225327071328773552789571340955793286889824868046245293011227153047423578892553755683511889186090528164169068316906978137970290478829961610506168278631779161701799990899560714825942353591732531248070213041965317522521891405876994850878152484549718135309684631351110169438348936697593683719665419140154539826472972336677344523275781666314182168739517978247373505658932111096246559086100723937459094867781579375530857969728605932860765719874314283341937798569349179773330775586540728012881048549946143268141061693959863562062663649326637957869549026910209249113243695191662294941310200078445857813683410336392951371635114765831831867604889734675818214631287887806917028458480911530143695607074797950211841847751454839743829293566279009301821370979791504926062475608169192947024285746080660973933559860491267402055901823716581385695231110262498937252121596702287762760298471041962052866987959668166973972910588086347803684234432760741945999712404161606162658392434659088136430385203328277996528320741539458583518571786810113825812189029152690954321383999957486917812244407737141326796663055205405729062691471788049989052494982729940616750141345065914709565317164649830023388983256711722995176944641622006237825317744976778619195659740022523976264002379459376874800167980598818871934968835895218036745677978924478940308983071088615741669665327471638795187364001399474071743464027101068170706023399953978737263007511931781459554276478697198711012753584963801146294190287024487898581565422564564389118126297382573697587882554873054293503190991394223155531257171551451000564669905710882854741169875335542019715466999574841178996744217198464073674221260776992721893125449802047770106468956829158837327851657188081335159638005209492866389415307252138889531973729731652616119554269388359591569653155311851511814148007253323050309287684192887229412254816330718373513694295899332111385921675663977234874629655489748051476236980567525462624163719471099716249254252370174786770983802922401428211524167841651754983936478878582792905174641602368162462926761834177694920133742679176600710657814823810402713289438916769589632367752611180072283329217651170433104518565514129484143845955825465396845088740232417603882179883833589605321323615784493008767563089881302366388747845549796067413987948497524025420262095192490424613202449596311332476003799018788178938793682204859480588311836246363221040917083319070911829658079418560540973596116970416410080728997855944880461294897635640313752887187382364427545797133734)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [44215598824877415311705928306590105975008292131060,1290496962452159540506960829758502063231263,168832240053316340906146524083964858657,10571751116407766486801801522428472926342500691,709458207912878744453898158623628606912679918802063715,83086161685833930775593163710030827877,5811881639222302783475966234296848071691517220823224996302,10176428939608488061997578148293554288866870901070971818462,214420586856167624037228553938642662774839111607022239884963746880271682556415]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 27035180034454069151490369675204539815642798777697514228660437964108614857677781901373552598387638945649609831420778964982963660773315294900129050404198283544655097394559309072139467978607522470388414311773116191582228652347013302012714586531177341903281753556442039319321562649050693901004493642245348404268398300352266697543193789747584422506319336398108215859287911392304015871720778732797794173179819110341997887481733409253528483054070088324572543631021373319677103697637486879348610561309016862805512559581148834351766360195543149527394276167271423243771681141312700127073102319285934101374213670689303686574838967492570479010361850129362109065046743748595166425496211518461605059959335682426103623937600313193180457667231499986951241476526701894844956963989474624389220766200975972691665107052314391200745344236221271547155382862526120493326656072717003013364257118311300553758587659071784458443752756393749485288791909687759075886937806900292046022630679123160294827755797362081821086671175352393474347160220904372947284358061423274046863684086934112334218715310152231310303908844698544519303097312204584972510060106162148450434083803789165110008212583310816187672634284231498446897716148701668997202877487119040303576504026045242352907992253668411015618061239513955319300254690757127448041029166169205410378709978086328722952377974048007416702310387465215658177363226260307727711684037232120234088048390449171750222674184328125132293196442712910638885471153964699014257025349398188890678586548478310448969006357469926884794163507353934844004884316232206489555902235512823969264745496629570644314278698605918795021631052881464511704205824361173700040155305953200233187555925598602828575257129830398862139728390947116437685716654009533281621451176834236114171433883711237480677484182177527905594894360506197338252208400647266903382476362786336758843359556490790226198195832740321293664648118672051009894499705105691581772916445982142895005212211635236871410721820858505099812549794852107060872852454992633412896088244444508198579576305968619972060258438873542195173378033393457334603352387153918054336673612024376995225882630395000769950919456489386627577159103139040698114873896609654445235168545771892295010870407472727662320183469899051137600350348968300034969019913708428741749165746417245805418442803736137710305448096622744071708099365344952989431374411328773735697638293480700720889597510257540530256530546610816960023267097370195629793608111115274720550340235046836195836662158372889045861743151833101306459325503527801655896036757853381578009781494588564475309233085703830699887286681261903965028794519534989090885601210340601760367317864016157443588307971258367018801768574128347187201401498079276947560487133551530355220406803791106184961)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [6277838095453804608696629464348828758926182320205472617053,10571751116408090955822142342085072499313136459,265985523422127446324695885,63075309895968351477100714691467438219549533589971760106853204,227305210361177682604610437,10571751116408090955822142342085072499312972715,77102282648157994561976102751235101624,51427829297926911120126252286678526456327694489901147782304742,8141325771287514494343993712088696135412389431419182961648,49907594757203310812098704353192393530547154862320871068891313587701889439076746830295135107607386344149736018943]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 31090999211903024767305350067582154643680109845180605601614394838328299362578028402563546775474403294896654566874269523067314814347401575969625170785138608365432360377383988862386645813994643741064195705211688587308593192327206445924197044039274306261224140274860058718115950930442255215292164459333910420879326830370120071495285020514962521578546137677050013459955188809814906083188662843220844146910902631268754446339284380564874586413433040069871512766492128839101652635394137680468859224512381088928941115263042603032101173562906499469282888123354270168735982898165739508274786756236693833669456292329714690124033717149246946844562819248547911528790676654076408557858468557958391261846296344279226041962654739692122195186839058696661547449007760013318315255424457816616543529362246791916438237571818719318838678929332850547812857894902614636256541295575642043814813598696940639499824967908699248616355215900941924426855371487664861372591097582506551057195518213151360772103046878108255181168222065073858811537897812147908486340103697463939851504751801378364675391383357348583889716930901202568690488781627399031294923874436179891947496828564560793024953287638992155769113005328953759292058555525300715813729183890930711275249653564555431666964121095826195558020447622678234999390937692890377341313170580123013071319192351070066870238302316090534622399888120960287189107659458632629682204050896305515183022130214133628244238696871451304953059453848331445001952633443847758987252510795036392094223608525649171606526746697902685742945111370142138912304185246387542097797698172131869749260157447497094558537143794551570371814547223836864458608848975815336564806385116092644935450419099739614854537200754697851061840163834756160444450049949004948599362352409471173832983306468406654036267881025793025703276950872036082151021513543036807289813943536456372884670508118012089666931234171820298971805966221007979869633993037706724941046760697566572184652894030576555373248467828519650321001447582416974434036136486257300020673127910743029975196544041468824200789586623111342919252400823804254850546711002469834022156710870622327187905598202863647447254906928976738558040650392851662818832175492728939757903724778862779878776070855734021123091742083441549655015926084297178434632673562381050323962366752430495568107928366715523693609349686028952684078295699997466591923357860838456430069898702114616470679302854986836517396843125167759392587215107794556845290485063882663944138324965837463672972044932340031001987861618582446997770228928001141082458779635879654259758327457763974652112152108335308166555576585812397507279598504377945440769223527653157810818766422485684783836040327094216966004401693873811981888381111505976679765017149747686524567628791545566975677357634069973518673176252277871485347126557478044797)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [3387186509157099242964838994987,658562875429810504528454228028676507912712211330291012,157531367486835881409378980727270856006,309517478252853749068027214,21252198551937204507989,2179028365406882762224984413550,152338674418424285179172207,1290496962452159540506075331975573583353264,102315374132093354037651493365879330480247819752887,2535567196015630295672784573882,1290496962452159540506960775691111641830843,2535567187750336007155529176508,2139382853850444941251958298045,1290496962452159540505189690084059734529515,1290496962452159564686067463794053841606137,1822426677297928377484245915130,7258629276490468008669710803651397128357727202502018094589,175312839315207587128890879]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 11151970042253415397430325684732305171033392868865317351077484425858975753865178600017925193596878810448296070798778402660288918138207590459333231358498704116550963340454976372224995279016565442804133856264297601738620896615165923971021193881509059863972669650606666286649828637862080403573199853544057998478974846942732580844118493500565017091170567367805687536922922405746243800458199867329865102118650308578100175407687207154231409369804846535651974477997410019382669593373144186536648601881517244939997517864003278850494211076444713651266259465497066122372797779987882368227532717768874603073476525633364783316320976911775175200886353616988842196661677020696162243185604939559778230123485196345821392236814354992189896144419172656051425602532374729558134561188815963995266733816382870160392228773707303578835929711149125127158206057042906982394045190513732105176886536440172517469160559965069853010642014505618050537366242842634474711704953044524678673041409711136634952333132908480732412321476560246185176772061889666118420454005331686590227374818185063002639661216124694276505261215058737421486358796688747475799727829583396271742153365003634918851663367049497427223069296084906229760309675599802873963077284840097497004878038068159294621430832767910288298213770950026842418651782999967921501398493466563671959600038741935982055406523885740249095319588996276724860913876203395004685227631333505372042641327957526463173256449835854765689130943168002959265697009664482835757855807498217973431719332817756333369464572859045681425687167281919728393302225353141690887372240873898705994386539307999386323089363379356712109797225447179528731991879848036385505830764667510180118161692008400845554214876671536301488005153801821153851179513560630722312709390285409067741968774226796018705272536199515761088573858231976264363314122283298518931495021222325629820851151132504051365537847360649935119628060230698142978947384921184456031147243274626330424189312827141210368674910328902902187211024656853100127282946151363456709082273825856593957564291453838116255392521810281949500437551200122004085953300005700502235945885077713361861599897833899585417899197498854570697174483274952832951726522136035901425528518669393025928097274384772009757879927775512803855699805244178894915949740479237166288877240192913063152144303628537858506311950187591318629691078437621080319265862014090845199786576759279133682508968396722622485458862074401290392644168371981935783133113694544287251054834967989092680891188919793486423168860547488229504432914637865245205443425733207822376591543489522866544497985515635847174261396587730095208565039024915222358147583445700509228889512006584587508576132212588025285181509378177782102784209660562448193164658827936181802767424549719933280517192173649373843646011554699453675272145449808385971236584220864446804441775845)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [157531367486835881409324913336849454669,10142393341542046552931696724694610,265985523422149436558825049,27747218096864454399579,178933418668031712590321264,709458207912742629513612308113319538971034099634820732,1465896314926130992763961628330,170825027361619356374181984966630889138,21842746541884273088196,86603785515865561704353678517113729344672141596364,709458208448221882373730730798123184573462635808052950,1290496962451911947661629317527575519450907,157531367486805655902435115798359365525,1290496962451911947661629317531975445567424,86603785145617074952177799122851243067563978840018,2416720106504845668766435268564,16949856847845725499514807516530299914130216926,469168619146464113426367905140807025518676299185724367350302133979908413855864330250042414136005898714149723642222591]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2084579078298751184988732290852326649537616583353796278738271962473742641203458859919400100678063992077619430061054860537350751042949941432535478060393937967387675991230159651098902198494535075467711029093395042859449782762093699193241000454365882194513012629990319826501568200383796809384224049316943990559470432327748865254177555342205479583130928390880597453701088581067440058289052615988599780709137450556061827639797973450080769941008617488495621962252629049114088997534759767818030604400899895489197818637285487921933552692010738855994099545090331598474545696608065766800242256610193388343150069249042850661081222276984836949786340285452503602330838579040330070858177164215461198090153125069380640277508211131669832391359463259353263789024353224731966953688312088457109956723583425230801819290258971531103833741196451784375471295533106996728471458304300784823339139504926731705411707496013065494313651228747088568678592626842163805539481401432262949702600018072696919157249826942790077285106632909275563790522538454874749058979484810018338040128035083738396096246350821050557568990671774428267545160222050286452551698690251008135454702989457814767608210629818525692081375752167771573895454734581646157281106746029051546588806146020394080946759205602484267123615281220549292507917723814336988742509684640617045303846087643913683550858528785627271310125318807784871302774546322014038343313692592978017004254237145832429267861824070481386338436727953514410004701924384010312672933766977264711848439877789798973232242357484495281232808303331233266198341205041204880932844807262139593682152455292401524288343534633672623339013461699635137178310440484097204484206472186053614953903387112168156915137862928426956332266423096363795623686894655065237828279155719214411043715465067773118748197929531761434568925916439369621732048011369002092304842332797218185726759899137715584427875350409898974453930869703160791219045438711262966364028448857786320372532741581684439980058410974035853907137968507581113878829758740877076906452626643377655437146426646542486409406469973752457460989412541853660555090346221957992179937901472013357172773374350643722800515967084195993539415495382783049227862160706373704244721717225753636471244729266463014124719314295049559937630883618892354536843021612133337011171444015768013702532440984583566090319869999250245752890309450080552565985414562832468417618736742488267990737914734722647861536136176337581971327680683866071851613037994775475843653932353006827705936137699794598406435719764883091790173933701965676661115561162382137176957821956334738622308048249468210781820864797465322991678720359490947985702294107933024136840893597497596912341389739017270625207643009301989007981273521053030219879376673455514183404306957748735511425539898587717188293553815335946722206946123176788758825929122887884184515124285318720250039227713849997464178578013417628663658627051947309950784853)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2347400300008142827487514515546,297427631382335915475818588,24499870344023634630751,92815925797903841186806696023224812765852976044129,709458207912775298615327778715571771264611152493172836,309516887957052173031594114,7601887340902721610757338012315321916209457934421734512800,146232605004109228546926476758067599526,157531367486834672483721495682265798964,137391725660221282645699120649302882213746573760823,86603785145617076899526824907309717838658056149343,14273870808714835251804194806559389697088444876,3195115734450917996625936558730712136682094728520948157273936889534940,1393958759953553045959680856516461637294561,47610934388499968544978362986161136823001668893620039884528100,1290496962452189251067903624789122992232935,19229903257666706042733738261895659,47610934535182120702936017050982817323249773691972471707589114,10883961581090857837635817949887816563191372284,401550722920762784486519376841740481604547981543845474582370638335]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1128540685601998234898558960130954234815220118234624469317380323752137973708738314022645872478750787369601046167439193925892909517079910258954549675678497622861869192580991945807179971666241169805635115161677547096474127937594280921793161847457017588654877884096317931003672524505575001190300745497772270344785452171821294623547092680331838608177613406357364983210277913945450628402802225422171574229004175975622394021363919458459984544424653516415389438420094038449733865741956356342935816082131793488500236722533814416267338999037876555935794419521214380121587595655762350034248657472343740908886949208354217312487564618658328270161145270553645229771473624847753297708296458046839854752751103069830496203999926379556623464436333771568417042313299071830500216911359407089617384487072043349712777214546932790177662889740048292836357280020411976740165571373081671877154853559055462676250551942826465100138593771801629862044595689277165246706690422649402094118019225536526713929753999927545737894452829073430008063349033968371510557950438686945741694971546664105447386995735890391213013082917618976234946609482326525580868773915770480001661452394314743955524254575814487553316885995433994260548470909833580194775785040009115218346601318411981087809323506110979992393248921314086631779102637945829099764888310621722310872462223445137070492264980485021723113393797417825100251957559001082434692393650280946528813294331217307367456069437552771154457550836306309944476818999406014488732354892168889017489547123283211208651895307211485590197906735971864554753677906856668008237199915019796657805882691154788144219210906694982052873017604754834617626948119205172486879317082140822005014054479060353699774078945065100040410070155977597279170355125730969492694932234721261279867253436398358807743044827226184971293867921434362764118975341846003450578436745377285284817830191271678927445911268742470337891887514453257106241497607377944904047432058532942700991363943782820362316539491154523790161347247252684150875403732880078694086990163592834984713860709802288007194397636431069486882882336407304352152123741439233715708715002473208238210116465544938608753990106631863723085153539102851688145489391753844860366207520519315729857924240098692735671303373003830172957081023042546817729931207298854778714966070653739314479486548258283480140267348820170299697306784247535478860607542996485329192586130234526398357627172103558874903504477799139083803537463127123059498615664641784287491848930017291696533300008169503780341937256014521581778685065299258318687048022205948363311752465198310168593035021378532114799452285833602994002525294321045824608026643687683287860232743533191177226848268641719996085612361055990431354664522439533304756739472305394714125522432348858735749702412440110056557503405864362877721653617138766487609262329840669264636890268704200268096572501220160880655977408165535663740235636601)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [57052112452848358502031144822784975325732723192017828900166154,269610677027052084219632505,1290496962452189276455936132506694366714761,193449974245240891696241547,163514841351767310921458948027887475596,1290496962452189281291639410965211065539474,1053677288130444207196315768878153907068657576679627669,22717259485820206041781312068148119,5811881639222436479044171688308609562248501785808599833498,297427629760905881284533147,286533720220441415450024864,1290496962452189251066132305003685480946679,86182474242652937891507829669735558581482674490014287083625471]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 40647140102913143145923135635810129600547680469765559596085621256123187687365445411484754378711211275562996571703073341638539904285078117962055992473574202008256043111440489634934339855896549894686813773531812696995005077267399161713515678926380195466405171868640422320291509642517372842192062099694601977664608239019040693027868547270691802797548016510261161499972014636440762613353611032195179503298765010051326932073086459178086562510975637338957459001623608560979875422457537419173553276066216093269807034132539021516228306459228782457490402479858588035075752456824041708585037849165339675356119473880518796530250199365355521797509831893248107736698873606521419204433036701232347078215464844188753209966546535791314307899620582023812965838713397133289575830849336555935755077458061173624894868688235304062917292936940769661165070879972774651003428015378972503864200665278954385276612622585799571079541350238569514158588117612474498830076715349071118812808635130115562012364094369676855224691371186784623278321332560350563544728496809309569191468528757716767419527114311149115549658509334929158081830641537323896951594169148888886465186509725006358009361908175780008031710088204145383985461797212961484806381065434866222678705150974453001750174131290920497913266719949048058060499506437161960979987355153708238649774410770303505845401072428647347679749819491568145797881045052832333960824287255858226073265180593532640972601569761600745669649013050777111423535380278626863896179781187858856173733327037975990905382889127641046362934422566059473556320839232574467019892073637118439015687375611848406269623643161069129980778414577984046028319214300064169106250546122510186690427836308525517371255814098493698260091224721295395242672867334443294903989134744048391327942610955420496548034070721787903215987296597882963830502599204038748244820975344309618544392836005669733837262699916827324178296400591570744175408371512877672786295379164650995205865719962365245075108349823987295021641459888914480967537456335872974771346123795139858382349625098963097900835869961385727329478054494880330366870624312731035691388719195034631935166571292546973808277132018800480387738098196730108107516368924810069097546099279346472262686279375364229629769451420703237137878665373216062626015563381251108924801499957365772005678971931077748253548935487841363848348754901518383268119791111346564969490667994454921912127148870083924710957351101956448191693111851457053712471502591391278726346795600750921717731023073875062937999220525000321216409904237520303665783891528110590762441083287183699320395892169134800524561137023000537925687015688059289021078578208635080448568204155219509041935291520744258491547596621789686946908149634977671138329882120365821896474799640200703349240105480000428134608818662075782754458665570909744566993246516)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [10385554468565230546141713280195836,44617553019237790920903715173788952766025611649860910526577497464527838469,1290496962452149636986646492629123655458142,19229903257670838401706997050695060,3050424500902124420003460701590,17849986322144495883194066772319642,17849986322144496099410829351214492,24989077512599129068293972283940253,295005646555451254485179806,295005056259649692946292127,17850342877890620687863421904641440,168823963839709394596921265026289655206,3109815400085126236027799657896,297414052957232453124906409,1465870931025910120487252024747,309521021829217317921054125,2178924393654505375593337085358,2416724951358573900961757814191,157531367486839508186783739632455966134,10061263706753921821869053246725565,5811881639222436609717253533100093119666460230959313477105,17524893318363346572004256924851699,12008384915299834991005380117290486,1290433157317584309434345113257855851191803,362040734103397198454153481924202231131611675604228067930887970303]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 112336880261236030675856637939599763956886681907362023711662565678002097229868566261992448130977171369660011363924729221995925152916336911407170630659419508277805060360324718780369546162651582234541148618435203119212739781063336495666657752338737368225446879629774772102738529871112051592095897331499667852143412401192458235594853108878130435456456308457745777006618014490382016244170143555928995188963805267255667934033866694062543170152013188090607211637137402042063168963077604721715465044311654484607262201025061795634914474169899382485900083596776164667495674840505865670043470594239586322190303437082487001582654722851241200847253694550935268011658857713852927677920655412807485151995381687353061405471019312008676383221395014314462457506805166891762207155659957186835491598288830886781545335113743706813471064347965850413854245312116139195713145865023812887839884735505501609828697020544557878310622904198127389145916790809004128268366690279476182381124721946130360924988256184440411180671122960557245114097042957769004443954035256927177154824521281832700086762477716773572903781359657503943559655036560263550483792772953643799062955369629320779115235290698856835370655818529307919418195294987485808220370054116489924878889913100008563389553108634576936836190246705604569294436792509131750513911253570785415040394443873011984192434367321213785930485796489774304043331809836837138490842018077829347042727189890242666264043653685602470370891331250105456050218845743358613482626839992762306745377027413610572921359362957374863514676147602796308128337193796670029201176720329860730871245159108897464881624839964925368222716374355607557034400121206381242312641330431108490540856216502451194409890281014910144728696958439430369479321325505652174574177830168450750358541521462014820062164677592302635125519602007811670885627252774988034699178439078479334987039782104451635038444205167931261681718602552263176443821518168376536186523600741729364486446640636594360308491489882659693650748375338166278167177487804607321435395598467542454945706386636182584412477610032252128590951100742051715254220999687466202995662855792236644891568978905822772589017581724763354954133685103270165201738246908788129082463062089044612961728553247215367196910839347879845472853112090003987198571665294286355778000906760815591951103914051128403614878270133820144551705495849638730524975651583932402107535801610007327619837512626288995155589215697276137525878795294135456983528464782404771712188640534688111870759887732776844668400568426599562294660454760471556250343107101118403085427671217854897337479966771653568428417808411772836071955271038611134565481733447429377183554270529210934257820395080752099485687205294544845529598373919125805414773536528515805039014209081423169497293996268347510372784818702991834287503074403243440304908627727351735350068475733574746294091454567584216439150167029766813786180812961828337192971964276411663937)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [891420808303325713831813733894,1822444807495225248437230132747,15543204025654216833149153775218936089967838238182544645372196176016460523278466571800,2178953408464904282616462335543,261149819711244188749946553,157532179496362964930998774213161443052,2347400300008647265833373327103,157531368031618966289381702326927417089,309521021180690181391146755,2545491268658926432940094578436,1328619892801099339488577970162006494732073,3109936296946732324045886250864,157531367486829836780226796208631603067,2535567196015630295673858645884,1290496962451911947662515013515061454724991,309521021829358071515537280,86603785363435012059960355198357036342566641229708,2460621731188374995730173539246236628046811389554851254382335751279735412955439003,10571751116408009826180098005961033885961445283,5811881639222258073082582794048655247189443988448275488698,1822441187801712511592080105403,709462595629223285613880170898524437424628999438229449,4477440178070850645210360990456140981842959378351579957167484464434527434967916001956975313943729012585160673,64804645780158025275190407899841961685409563586341605340663882224122950161824052413463753948629229548,7910772286507737160281658082337165295422101556523398589142474652370191736212139530502612730667007]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 33953212751486909577877556625614062258817175235636718437692249885071412210333101721777043432397316105064634659830015400241540294268521084863569565105362259941093134156380083221690034843547174681766118829816590346801657559290071381183243918939043387056302160143086787814411563571428376848270084412894886781822739438924054178415316601979171715067458350051367042397143058893972830549728138658090416780788893852251108635545950349829588035116122536188029285172934893725228036543578244159297206890791430796221549704302846291212241414829861927741938325068434143466864148047450098684682001242297739802907090398689765992515909327786605148978958467940919368814297779043333297432888627395103362430198463919162535188345627766462571630087912992519817618350607721070574372271829937872118566783451725255918689978627683374741302520991447980454439676719782297492804121184255007634285196147739229055208249251292193529191069917806681850154890882289367683898835725042346096379157950566600264426173857851875133658727732163006782786789106548473625264874241331500783856133261655569091440774766982592275736838799035447384256144013493554790870722665015129447975302231052653354559423642869070045922331408190958369312034526957506744253782159250926248291356703294568728118102575973776571071900916185838205123107140556296965775069186267079040891563249831709234880779176965246627839440738501238221306884366615077404457528629845830610684872115386337272760207568045034716354072268926192874928414357762633610797586074524218367251279678412767623627391736383044353538020822058427336550041688771082619101896305554620457772815475625311125037383382598658162917357784197662959286301799678524149662693422119915030913222240924332331134578783837220683038341718209669277800432417018010165048698373861917200232638822027662052523845748407308574885413619993478341277845575109967904916735438756125131072060971466650569603213724648005949754423795982335412919830419571585508087855187730624870601893232890484533519390028265343687072380992080210589392129172179369169839493018165437790030739175164347860849879972443109533318984740887063465032099681236011239558903520974546769162721887989189985810872053298854263846576088616137061492917036447492267996797389070340531809748493234949241408717944587720471222147318654519698333954152752977434827982783700543595142284230837718348749729085748977258058586212114720205494512058773781602612368572951390944870557466979281205391789357852373548079322212360245411119407863457485925346481571490640671554398837303283099011012184187353823284617429207553105922108615350243240682853860834171777892594741421798498605358455966437347178256877380801717087968313531419915501333481181537998843749987237506634017842872582068170421692342755417759840514007531441909882950402630015098296909095035581473960361315671273109401846528477996619755551163680000471249587913153049349541911822165370689185386029039086105253345221)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [3451286244056174813408683240097166563578063370252511740542444205138013,1290496962452149636984875244903478131613845,1290496962452149636986794066557519780929809,37770831750813486561712488179176626838814575935832448778689585866555023702,3451274724118202656500401878240791585032548427998592179892053755978239]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 25620658358940967112320090381552616103721719667619463625867364554054888462704474636065267535889587229215019225058138052773722016257290968984719383498639197735876200582140914324535844103290953246846361761581163709801593056051410338611846852485931497064835029904015995754678049918636559176514531788094728547729621688132262007081779647453451027631927158155917269318622149362450388526117086575533388323899300884998933114290784610778115338831456223406799410679725369269083956530663483961291470721017610400186022767469350887379806844871554915219046235870481892209220244302989763466803995260180978131130839322204591350579783597120077259731644567469797504043344294687154174949326354666714470486594081338168045067273518221192181510152172962779885873910607254897962504530113492191695040790575280391906712436110025059550312226145260818114363694989060798253567758836418150512960276403297420291324400997662512143921109525415758769849017688855954376217472432277749573081444297626237452787410387460945363218265255055651137813324248766179082574887090010544926523621721495455447641560082570347502187376050449466072009807291615325547605582793558833511808900041569626049267071407202374533283992938609761702565692255972521102912253306579160305437216931402024304906563859939525453603367061324367060398817862352009724086677553752610765623875082980725855692324699884609470195233233175829536495791454046578561446051930525660238673694229842386521371112966033017549844892235441577293969477849868851629452528212541856309624711461068759756313730814121209570429517283381471459112683566828452805512577853644916141682201977786372242798212636473302235538843426895039790679241975570279781520306637189246174256457366955247036539961557613996944682225635651747137679079579829048008808162242966825775925237511198599332417509693368863381711813755326020935212070139688967549336974508197712034272370770454404413528029405241838454920896640837133260523266726348333058939838683912006921624861328160441844219999659546523405692288201761226089956370925663467293484097504015941339442861579410752011087977164159706642104397867649161940978241075729854696542109743953161866511009428002485057465136007257908417194467872493318658339909821101231586138865937920223917516118479502562822932887905349530927280414281701485322371089704720428995341257638980315293681958755413826247238883786394941372579882120106120418874753565084038800083803282269676035827910973886101014500984151075311943593185479352377529657703738331646105038168734567223174191517045661635388686618349822085041913440042251336026744506747927418909433385432155980206675793955146405374037355835007039048068316832456726546988043158811058331639062253327054972488151124131385960331836731110584023564787042254696645519328486964)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [1328619891826830596033497972679343543837260,1290496962452149662374679216574458899129138,26936109645076343599570751629222716,157531367486805657673574790235050926913,2347400300008142827480266597253,5811881639221187566525679075459123147339070909863848371091,1290496962452110022903618112717087025587144,102315686364279610336943085875461970939360064463818,10571751116408010024269850056358889913605317588,766334374218460286763562979297468782138149186428396503,153190371421050958027442790764062890847638285432728285619839915183715314799747085401515007]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 50900621675333326644252340073716961518895921540945974786151753614303438392078307295642009313477116712808948850926508290418562298802234737906480705920579567222656405290526467746942964021911808550100628126320180961227193716474600061929937209219893153543405764048375747376400075867767276339961855310067782089010191619486844764356088806711889565830965705128457463685020511156459788121886110087959577353139402777554884975442045838117384424882458487935483311422248518905826942233666861766679331004065008657444771765454695839525145531539262793787503722028711500885399441083112882562276805386608515370938495788646650730972463064121205865953036369348401263387903923848709952309464065643452536899385140954650704718710090662690721189707605608161392872214122380094253879284816150988839657303370737351750848386479103383243150489441239442527667596385748724180648134256200640001148645747528141260557990454727615340659118976922740819167093588930436447553298496295903687289015330153096397703789412767242057626536774640863285030662495263994675589095728527155310899374857332118598081255894481924280717990800283253757481450200497016000669535421576022413884550202428319436410918583857066259697174798004474033746329071377358460190056086841753013615518817907331109347256552950430396940691213405327581573565971723686089123664607438788551249939384913139459505409284671252686941662782480317081717828573590172429835103294406734554194782710063235818983039716041715143793190546022332331195374042480352628782761521448138616709916154041863880028582155432875232575973214625707858490028515724347685915614637868557661802847167629498657617925679763957027159543475840620631942755855053696049145484425320590910095940845902942261141777728904980633716955804783735301021272122052429649124439297161340408938180709226797260414789153231659037609246194395736489190831515569138166111058716117090150918191805930540685720650610074830682376388753464647961937859108585598900546977185432557919759912501644314627086836356615665635457831158972200637506090430532229303907389567002247034580171034271334582786929662818774691435648506201218774579022063968845795293530959358196492284685176771917580553820597969338058147836699560258453438091043445772457914430249041497728422519411870198513554956735960190618309779251426382931976387619552408153626427678347827873632980546345527109249137554430419073236516840693231548351357940793409550035452917924974069443161012103023458844298100005937964587690052173291835024661808006658548142135524705659774271600843465447811453700277779114092131579403824021088690398018753226164708276049731260985348762131056503373765830653147542135232249846071370082712913327194229818751753991327860466417610362941017669070165606462884629416116888064603223897482334555662284630588383071471485732437165629521984849588167878767552448257051010431780992)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [1339513581246202809598584825222633883395229,709458207912742623531761808519076465570038423095141538,2347400300008503150645297472922,2347400300008232934667655243165,658863766021046400477875163374188066301342,157531367486834672483505254725330068949,3451263202169792572274724178885125052207233703074015751371661734372863]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1278424714201616342463380718133523246473694043802647654017068033388704795294134620385336914912262208894550069196100582864513350343850979993873783778394972157227847483034800168044192383819623925788997354364115797937485741570070901556773408095626265962388341246556855995369801326962258458843576818017417342285442614084751057076242782933731993263470704282172711023502504918848565420531010241694388760908739867113466956880089826300856298192006702972861416598872804703810369427262778525416266688148695331532448580801216027802023921269276972104553877811941265852442585065302490919332285445511048522299845255630538159094677393540528455012628453465976053082620262798685771057151580756180479767822209300193747929272170185127926032754187028678125172420454653283673234073407989125437600551585879937673025539484217140516910079571294599283507382963940884377267746769935696820241376538815061726941274112079619694316439791334274216137849752027045338697840103011846516077427239686225810171379272599046473206266855664923281769266840652664396827796890431693131867633601277544593360697169985119161752424226645632072859643616195760691529866188104126769685339265648900907288301708752661683508287497410819017300064778888824716788360629340004943288538266101307690369111061840022325331101405754398032774511760687637294192733080591069861350734762615411056679462092664506283820465050537170724137838865001732587934545249062936683249214157178709497951292975777338455031383059948127112586343085566183272145202886774633128373745699731121300326963872114640242895075566892242576295614901509268161683776467506957127793381149498713958192917042301494939879707725263450298932994266535242054774981851323596547633501343844186079249902867955001564548786426112839680532530272697563061455923824125629680141437073735272375711995132536683917192606121634905145111122351942395372978919021259925565997738353816061312219739544797923405281843015191998348868251949001591429349134888076763223508471481526062766288667579813516600720024775842088312926017371373958345338370377878568514865909724661429221510464377992871321357118046035970276605905013385131781108152291429485674186682719244345466538983895226279104336150267684393411448824121854372152998916942684763296324319034343628002797406542962464075107478317671169083486506256106743121121926481424499877035848311841880956167790908212594730909497092494218363526017598033457585258206117271850746213872734120619160954225564993049303560479268039075214875143630841603248732098480649635299444071107395910204333080857573431902177461110620447738269345444610627055594125834214464843395806072454725440752134573527150728203819210634218009152675567852521875306469211458642181364551516862188044680190361658166410247882070924178461087304598590399633392932219155998366249974435537227157141986600)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [286547888184587747495175992]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 313 s43 26112 (Replay.Compact.unpack 313 26112 859461292954307831640461608555378027575559845134273531837178490741291078689735420357915018255569784459010011903018052460338990458367753299541402080698371898113230255840782858369105034370957421104919609253294174266908608049285898218784270499779651847789529475826043945447309884377920202298877720317821110267881244736157275707567221806831712716006239557508763824901494367326832185145902216622375073615960474083313494744450641826915419954722334501571697880733735710430612212282093417040123602331544467162072678978618003556441404851964775591850742525724133464468386527649056209327943779081612043298407431456771494281627544291089540879109303350339289202610912657544895781349696929583471709931054097246229121654754043371172894472328379128164312821734821013205066129148009020166783770680527175892874490117211017776835470214973880264729860900859369772314800147008040527582331460450342987247752450569971598638443300449385177287624871342035220331556208056852838520255411778145995009979493752822232834966303745693671249977624433415832302188506811881731710967862408104336636791635519731519992484262035790466728693933607188298166116468645326959935462112315277576511519903510161206662002739958285795162066409651112322296882869867712031858317080175842765388110948580733630134608189868317777247264606448664154606271605702628270656236500669777826767588390323230104838918572655897436138917014391591891986180064777668502801457436276332179409820518942789165286692647567224487301665634320176390093053089626727735829501704776963868370159765198240537821937982792427987893880305126172628089856414165882687548158644819689574808310009911306529805051356004006601314778984582214058129090604642790498665)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert033455.Roots f) : Sat f 220857568093964738112899354638119676381843827365493312256625376103497728 := by
  have h := step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))) 26424
  rw [show get s44 26424 = 220857568093964738112899354638119676381843827365493312256625376103497728 by decide +kernel] at h
  exact h
end Packed033455
open Q7.Orbit033455
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have bit3 : assign z 42 = false := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 118 = true := by
    have eq : assign z 118 = true ↔ Seen z 53 1 := cell (x:=53) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 110 = false := by
    have eq : assign z 110 = true ↔ Seen z 45 1 := cell (x:=45) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (220857568093964738112899354638119676381843827365493312256625376103497728 : Nat).testBit i → i=45 ∨ i=84 ∨ i=100 ∨ i=148 ∨ i=220 ∨ i=237 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (220857568093964738112899354638119676381843827365493312256625376103497728 : Nat) < 2^k := lt_of_lt_of_le (show (220857568093964738112899354638119676381843827365493312256625376103497728 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (220857568093964738112899354638119676381843827365493312256625376103497728 : Nat).testBit i.val → i.val=45 ∨ i.val=84 ∨ i.val=100 ∨ i.val=148 ∨ i.val=220 ∨ i.val=237 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
