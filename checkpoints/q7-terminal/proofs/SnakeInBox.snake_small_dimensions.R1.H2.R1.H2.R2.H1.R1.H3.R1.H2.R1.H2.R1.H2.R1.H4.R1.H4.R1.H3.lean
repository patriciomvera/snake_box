import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
def a0 : List Nat := [5100441600,9395408897,17985343490,39464374276,43759341573,52349276166,43759800327,52349734920,52350259209,28589718409227,46181904453644,81366276542477,151735020720142,327691245096975,362875617185808,433244361363473,433247582588946,433251877556243,42685992981,37386885304343,72572331266072,178125447532569,72572331135002,107756703223835,178125447401500,107760998453277,178129742630942,178134037598239,318896225947680,354081671909409,354081671778338,389266043867171,459634788044836,389270339096613,459639083274278,459643378241575,332092513292328,340888606314537,393665164447786,340889143185451,464034445496364,72576089821229,208916068667438,68176969437231,138546787487792,208915531665457,208915531534386,208924121731123,354085430464564,354085430333493,420056665133110,490425409310775,349686310080568,420056128131129,490424872308794,420056128000059,490424872177724,490433462374461,94567933251646,217713235562559,217713772433472,367281180872769,499222576205890,376077810765891,499223113076804,156149175390277,217721826545734,164945805283399,217722363416648,217723437158473,437658516033610,446454609055819,499231167189068,446455145926733,464047331971150,499231704059983,499232777801808,34094682193,64700649555,64700518484,68458942549,68458745942,68458614871,248518890000473,248518888951898,248517816258651,248517815210076,530028231430237,565213677391966,530028230643807,565213677260896,530027156901985,530027155853410,565213676474467,565213675425892,31947657317,33021399142,31409672295,31408623720,33021464681,31947067498,31946543211,31945494636,33020809325,33020285038,33019236463,26577834096,26576785521,22281818226,3664450022650534889795930886259,66311590004,67385331829,65773604982,65772556407,67385397368,66311000185,66310475898,66309427323,67384742012,67384217725,67383169150,60941766783,60940718208,56645750913,302267762492004626020765826,274910391472259,266113224183940,266113223659653,274909317206150,274909316681863,257312835670152,556419732115593,547622564827274,547622564302987,547622563254412,556418657325197,556418656276622,538817880297615,279308438048912,266113760596113,266113759547538,261711419117715,261707123101844,560817778692245,547623101763734,547623101239447,547623100190872,560817240772761,560817239724186,543220759761051,543220758712476,543216463745181,279309511921822,274910928015519,274910927491232,274910926442657,270508584964258,270504289996963,560818852565156,556420268658853,556420268134566,560818314645671,552017926656168,283708095303849,279301456892074,565217435947179,565217435816108,565217435029677,565217433981102,560818314776751,560817241034928,560810797535409,297428516916237805762154677,3723878398533872666546276143286,3723878398533872686337485443255,212691814095014775953551545294570557626,2466273990019768437023133438140,2466273990019768175309298045121,20852545625784340100362611724095690,37931045989389130797262,37931045989392083587280,4228957935152711777028874834130,3377255188124370147898277368019,114634297556,85080409278156757989700030698426601690,37930991605309290483934,4486062474085011679,112483799264,112484323553,111413072098,101210689764,112486027493,16771320209857839734389794407963275239895077104,2535573241236087290407286214898,3525801946881099906468215394547,309521760131528172886528244,4576185047929950457,4053716909857444090,110874038523,113020539132,116241764605,101209510143,309521760131528172617109761,2505891698054791865644159373570,38075268793209763008772,3495149591802810630,319162319768746440194658567,319167042423459685991584008,319167042423477280056840457,24795162540335207420170,29517817253581004345611,25385530408289024741644,593744332591376,42417525012,336089347386791491111817493,336094069753274360757031190,336094070185633119124132119,26861305980577678692632,31583672463447323906329,31584104809011551473946,31584104822205691007259,27451601799733551108380,32174472685761461817629,43388579617984232886559,4143681137921823009,4143711924516000035,4143711924247400741,3351056400671379751,367529978598566580353241384,35421207775309452284201,35420937548335619248426,35421207775309451497771,129757137703212,129756063437101,129756062912814,402469848453423,398071264547120,398071264022833,402469311058226,402469310533939,384457006108538434353041716,37487243142355005411637,37487225116960305910070,48110946171231213261112,4143751515256983866,4143782301851160892,4143782301582561598,48701025817604971893056,48701314047981123604802,48701314078767449182532,4215817906461675846,4215848692787253576,406215605132538870822867273,406215605402765844655116618,406215605402765843581374795,35421514079465256784204,35421784306438015291725,191337842970958,200133935993167,186939259064656,200134472864081,191337305575762,191337304002899,200133398597972,472847183614293,481643276636502,468448599707991,468448598135128,481643813507417,472846646219098,472846644646235,481642739241308,481642737668445,423142632912737698654916958,423142632912737697581175135,423142632894712303955415392,37487819673484644782433,37487819673484642947426,37487819673483569205603,37487801648089943445860,226526510551397,235322603573606,222127926120807,222127925072232,235322065654121,235322064605546,508035313275245,516831406297454,516831405248879,230925093933424,230925093015921,230925091967346,226525972762995,226518455521652,512434434576757,543221297156470,512434433659255,512434432610680,508035313406329,508035312357754,543220759236987,508027796164988,239722258862461,235322064867710,235315622416767,521231601340800,521231600554369,516831406559618,54014336708352823988612,4576185049811194246,2416724952245224838518158954888,4630256802035929482,37931063654105624646028,115168153997,4248721444857789279455200809358,494823455625616,5709649635920062280547931915767385531901546898,115169989011,3733767406867821438183016108437,101211345302,3377246724610507064585909703063,28884171733995427360205763164541337,27585225972093525728077428048925082,2297859734012486453017665376668,696978715322273208261364538733333513376157,87048562510824029707964838,87049890856572108216078759,4576185048468918697,261159709220025824889737642,110875218347,93158019500,79794122149425116526809520,93156446641,2822650792394269079754901361074,86177124787,3179141250915274771734955692468,4053716875230843318,111409926583,59622146906760527679928,272035318491314928902377918,3525934928721257509079558001087,112486945216,102285611457,301058836456195225305223618,301058836456215016514523587,102285087172,696981374102783336587683127520878750470597,128950532044904612465469050751841079751,494832045822409,1862241785528995819006381937814351081312714,309518217924313865796751820,259947093583189105867461070,2436538037502888996056511517135,2228549598922160290212132721107,3733733552221550857218265715157,111950074326,102286266839,696981374102832885625458049498727904448985,297423793973217213431910874,91545702875,31437053366340579103196,57555030535047049515485,301050571432061097470530015,85639795169,110875087330,3377243094290768918002879107556,110339461605,102284104166,2436538037502888996050068771304,297423793883118828311482857,18256347681333354156123599628341740,4149726145418158633795534590445,2466273990020200852962547634671,111410909680,3119751561396466806824578519538,3773396000105323967916474634739,696981374102832885625458265680306111255028,2139420335421424096917827752438,2139420334093006322031607288314,1361279023846238424187659966608034996687356,3763601284147950011257085366781,2069153403604909313644324564816467725259262,27009078093749982368255]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 133747796681544798456226806967724874677467202223219899765046169073763856808776914085253058285169617638834714273501591010735090299113853680664198238535198296665147719211787292036265634148949171215361075991786075821576293108452182186953602512037002961037317358871621084130254366232884158937849111771682838429020238021193112414916673279602461108157123571781508758247260001239683420233279413950744253752589981223414847715053705754325658765181416140541196235847281856879237554794296687553526674264600066890913910887530609128846351839426547552812810951294756460052308783789544888006702568927346052871893694076771494963456085317346022389253804711290135399898608275581756506448178009270889890391408661381993733842563263191006128045850892148089918269900318331916856490032403787410754587453897980107944227912280175731846579841814394701138304051149105811061985210631553885459567940622333708346589105316925516470961385373012216597655746292167855796034335589543133467939001556501364057576218646936439632472672612432496295533483353734358637517973075162357979269454505782914421400080457590864643209351371577490607981128520749294403912329574752753911184080389912400797872401200888621789126544680007379063066700855460217187266943057658634850415734298142614611728207867811037183003465824665967863824192181393164892151441227893161310611924245931167813909384435029651792327841131075625025108645465844132704571976565982343165506626142587813456870898307546062534755303407226238920581961909132167427877434333550440265909908465872133016074925757091472610269153795508510775603111013911069869382219858265245094977738846791395496233638888231158195119437075613318588643350677650093345841080749752652740844429952237543819705130561196919616784978854687786247752087798870465103883731816185141650802307379968331804183683364805211210804734821010197494231547403494612047277848687716776913490251896268089111637151739296210339438717835319195822372905195129630440468527974352382114837175045841631707593061067824749754926073867485199185071793608362389491491716786804128797779379700569155475808738643001938558340228477278752003502210985982132533601390763964817876656815395212039611238304043808355381335776043069299114798513173098812127328313869100920381844580075385071455592304788555439368712789227473200428703416024566874281297211497047823869795894057047494652289567248684694260448282129097506879244038668859655018608744381485065558363312897576695190876358836220725373254775502131845369903732328139165563344431701230162517916149195759093615434817974193429039043536551412720532823291115691913011824389705104105801595486276258715150185503625471037507918862118615670513833534125703304198752340361829564102775798983648810944960578879565291671483790286080281586319811822846449930998173994216837071291345981915750729118385069472902743114966924732080006758266833611333780687852944677540369744210022346623154528190335126463417314886316148079597605781612261514832621483076397516332527297538497030191326290239515169801495747146267150990489929864502847184861065702741365566516334846720143320618204855449646493911421465168919064948544374281724564475774903773702111628330085932608388790964689116617910081660904906402333442628463988942945926085525221690223826528745502932909909129087531823158182573181787481212722539411092803784064922829593166756646953649735047546418023364815870350214938735040568446623631446114157405090508706538129671836546757241382750004272354943211866728059820601876412504235023093054710141434859395106915342157425182766749651479640268435498437750275730705242277278347366675986509828535060292930718871154593343826727986356722503932094822057017770631623260436078898833053765963082178066959764924626161116669612039527056933267192702817661267764127851173170134687100290050519855711502663173617986792231728477873121568158863505421496237922637538790436305591466567727499528856179986654580874637069111101209053760135615753887231285596500841576031827370061408346523010296404212388232004617034959622770836861820892992033158741548716500074898057831197070068220188181232768992810040912155030066324338092168613380822453696058538217532318037807640713299034873897373681231737881125114292471138142683686949061485274070995680792561591903542864089972313261577059391023322932508786294444742618507923373794832103415279292742314614519923041714044930)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [261154986114869045418922498,93157429764,208698694055417311694596511597906006534,2505885650621626425152468881928,2505885650621626425152201527818,295010370147117771402613260,261159709220025824889836045,28072063234584859884795290085921295,36159041524856930374161,111411499538,631633200001292682669240756984256817009173,261159709057889641234731547,4053730104536011294,272040188684022335027122726,2535573241236033247208534970921,3733767409229292945178363040300,3109936301521524854325854933549,297428516826132819005346350,110336315951,3436632779086633868915584406064,95842636339,91545834036,23041718623193778838602269887959608,2337513715282784948292176712251,27585225979347966233626715557073468,4161763684406006334,81881698880,23041728543638316726492927288283713,2505892907718823560785137898050,27585225991437224429762012187857476,696978715159934722614811496354023416271430,309518217924318261964444231,226643191116515259533446286412783293007,658865096222795937333104184611074956071504,658863766345723427390424540610188234330708,113022505557,631625224633317956246089641809192365199959,144237546115305532049136850800791130720,111411237473,2139393735511185351965554250339,9817646994826985257848702226797158,2416720111819003251632562541168,2139403409131531649038405374614,302264220284781517201019543,4053730089503625880,111412286105,94767059610,110874170012,3367337155239384912206964069022,3405119374789448352,309517775202462680950510241,18256367485953916500659467195421349,3377211657200935615718815568550,64474616915991933141948237692260455082,2139382856949714274574506660523,15334501987246703153018967532147456,261159413909768933439607567,261157641148831613827584784,18256308046692092958116259174454034,85080409585215458709241513236511724311,2109692847745798587875999355673,80427868003064573115442602205338276634,268405146651490077867217806,601693289048825493702850556217226874245948376030024669,27748564899480122982871284213552097,2535573241531181147978834252771,28632355569826340672484,297428959602000800630117349,10385792183275919045712803044922342,249905248999749882155722817559748449255,236950640114699193620740521973199409996975834530074413795327250662392033018659078946007318195470934502974072927334193347732837375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 13350674283325653904346747300669591015554777861637278545074191932887261427665158439154067363013330399117043860216763051045439964375325103636579444669204742559178651218784845772093903809278948388014280793073051304808116938291029840520813926229770652526244692308906766318860169976033672938355970657685454929415824759651400571655736981489071207992697202085064015051614221645464516831933394475827410681998719690257358827098046154597468533070713279941746872280864088676523426175272418724799958088489754174616430055976082326057727027829980171170682552075887722494538353529501163162105269149605044552145834580391088369232874598736965348758710682980176773630134793558463578382075024600088636729529667771538716671897986003390952223622148705391680690958351001588792514611432310430424514953936038419108763076862375954030231828894703521504553124326357260031177672921662452236452339585699763036438844163222401611847006157588056402928164005557938429951831298913119887007920829061951170271696761577618727891077022541884762633566884003350894498376793777999175517368264097342912962480132556737934529382211097721085689333823833670275360619240364962027897476392157623407925620027563848248680410856981684936556302052665886326260385663404207075046344900636329446459071451086849894631313310311938203889859543156779480898348981814696697607992779637244909937919393491352398615918198210376226558520054722300822486741568960049513246145845337204933258524341032155366683737747066037492273699835817703876046877390026038081749235895968780200873444454807921804266846498354299949741904597320424052852039677365739220360233442027346328060775813313641865252627005585596213754150611879610157694063853029562705253926864404302489787364957380957860838322978768990056878949953300789408394958461149133541685612205154641687584886995866751084578963241147640030574141116998782877925924395583252263887882720047794946322023434328626409732634105437390272424025292775332163939467909468321054794992879575069462084160872071317125602573688429040897484055317469960078403402503756439130824414314387249259440616710066634394180921604361298833353318075294849771392021762926267870280038534938959615778882695473895850723519611009619185522060882412839228105903791823762707605323600545513416354215602526101286014969301095866400314798766227337507323048208340923403598225289889397630628580812525632399080949584988456325204379262118199208746741655923334665626704447344669988582947118086558307035994651689743043095342788098214562090266836477629284538276081257429922404601204150328020018933520402352664273727108183934852554967473931836133248618128299940233486969066324575087464729381164136951277955730903842588021400942223947476382138530920666918685994698248277719871924298504314584510703092697685755109837595302928520449983480936974530011749162026564474852544515413840743959399461814888098215340553779132093309855855346439790636955915955512738750422870455440535956716787187797450702700356220175279926829012745904755583063052591546543129547519900525777382466437754292956114140136417)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4053725707564356628,18256337774184047831997414943790103,2265004514635331771659915915425040486929435,48111000214426741707804,73448887823342955774273749538235702415998681519282,1267796893092868020350610969779,18256367485955687388169717814432978,3733769825604958437173826884908,195421348761279751134913241084165854677665376233125430685423152431742658680111,73448887964904408340760420330438295616162113951129,2377078226005853786088313198020,1990830049136289490215827543496,19792429059977380615340986856821660805624091655181806116885038189315971946938567398911]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 202249791783127535770856091021370323438107662032641708751610163597777732112026370246182628844837411138377094983303001149586399305972806010638586213399077336920340111381433928291038128428330398991283983543546595200945995708059722586688542818014790907199815102616878079211529296006302805699454532870501020916159339373591328620123344170528028177781511910225673601934451566424005631426919043536878905938965122639182391928425096187257054914643090122516746268573861680381040011306520006660562982363211293307011385352773321539314500919220682573919351320919298104907282491589369697368650170815238309046246428025070260618295849102046663913534938453011136183803682428186160219174008481268149027730965823806210044369846701308254582005425142954201471593703701176872520979971556984327665946968411651647387398692616874824050762139777294530090991001487936211116532746867622639632419937946883726573982799005353347871683560662454563903482807278587757115017449275288598192101392667109675878615758349268796440332290704967310836616467599201199164423849345610537079735915530944606870311412865195979863497475122331803361662125661013916280436861285208802483092788916177949788829428742396904862775117254657631617509973685203040353046825987920600773023862777555762587543479138449847043718582386776684989149651831799310520526524663933801160026510176966393835229519441780156389728802942775966477791908687366008248391175605854476099683795310825420535158577992856780158288720259381840997478034183680390989928343883086427657836705367452979651488176067794899130930214231240235936363237614668264887659496812197065235556507376444572598611827412471924804703961101812427648833550981828627474542658495097858436342025753807203893040393201281083450632188034765844688224482111046545858109177670226061562162908823690020821545180565753027266130131209674166938587980181287446871783443747465866374571379849551133074066942994044942746665547317358365151794515512862746901586213079073277028024476404694558231223054311924970302007666379249595275372272383320840500630523757839153514449042033600357881940593030128833721485930814693688505650275444814124422442556406053789200344179985818380227550771273857689112586305117802348160614657401927707453278567469987906862200201317521582198845116399732098277405916651409275959077767118301808506247686562542480728717564064074010518142531107671769362337647788269467937374724566273741068394816032887775515540414399762120207421938306530094112545847796180815481951558411385610151587861059404799460413198501450207256626450654444225728858889090729012904202961694044898787227615740907784769383236948956275815525000851296578996597646984351980672459161624311046496641371985863362832689078253389097526173522828200253546743033764615267834976095757261469441083654394536278471747658646555244)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3070233959382329738056363087382,305890997743625403919832611,305890997725597811270817316,8965928689372918920716005339592314760812729995,17526121473371511968435389931460238,30830500659705648536647471449642641,30586784884764518753872997305947839,295010370201167567220512448,25962752021863400147132927416735425,673538884848700390495872426960267365342807285079611091,680645161709919614046996727855308655072983,5983536130425501538639599960353724974197691711700702500575,123321060204446070283442008,43391814820897157786889970144216970662462624037851057447507822,2139417916241583265555371267951,2139417916094009312965694855024,528176061775805922347453612031053631199089,165508683246398600224103450845266483063,82219102154382371886703177114598433774484549408633,5517630544680553778642518382009297014794807436537395550079,73448887790641283510390077632267291569691795036147,16950504684325989337025574618731813890298091509,18957914756819601725734960344874457648193476601,585868327001992477150492512049116542133525998277717737795255736319]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8143543768018967385714227199275599127329259800843532087896288048183941065500916608372849249442320602762274858130860565575287180425679783190533388477827780749716371544328031925618777132688285496360552895245491574309422084187920967335003351400114971435490090966154510310181743208557983110604965927909498520889184796853376186587681344390307979937147770023317011611354341207100257919050093019221082215422831780379104904898915489700046026712362970946119343715009091836086499003795780461608769515841054426550861301345806061079915530532026624211777338930712474982989023235222516262812113072009026005783577557534500383551251353642668393511389406290054858212831746414336950048222457334172014192159438362556848269233760261226572436406573163430818232032479397384052201525593441079157150469802940582791267925649575223555288458082213194023170305465405469325406177589796821722932913418290509230221126811286986889933734241934443801136524048371536648274689013728235629548118285779925124876848011292383882304297787122228590312226233517314229492019396853234264082456677580430761106017693917489616035136422045898455353704687663645704341548358399786344864034023321414344151961831600835666086501756567651875433403146150311672170852600526730029484008872354414179854116887709986971355290145696345995382251782245743846775566854142577114515736470804653952724262932139851557619159834242504884984378136053726656153982732408736655450954722019915484677428487998596417573733956580962477964600534120119828462186852793397661997804318566436015396228703062798002998943760732746141048259485195178000382288722935116647195651103432836722466588131354425665912234770437866486317114849793692567189326753987553230954844060411594089615008432521194789838326913846391812498191830881252896415883386057597546305899002931532404565236917015500011553304739823704214354850644116328603724913145904435711136766857739483955454401592872259233063666102888219153129992557930267189596929484738219514580968218530166200233265935326851159095065080551227261834024715151808766319719381352665738570540321022499084757010840979406694946429424990788398026284672578793509497970277951586711483588709011960420744866535713288700723069306688484453361445126211787550087504824463475523043087153696258918996101688151677138051656094127333028882598286667549686879240088962786845314340477540095536416411397935351052006116685394617358879950440791373420222766894122858217499658258102016832300251973504191647221566455438377896147583024511726139228393848429861813122297520252495438762655255952869203947967424415791294461306832588790587687492846831516319171575996078127917582687960205968843591868062363773420605373297326199233657351815122287684670332173765030965458578240598181468883419664889428429245945426728520700359880051978155160914091084906892911157120627450507187756265942606032158728)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2069058369969865420996592393442490105894970,116066324010511268015773756,8965928685381016053514413773470121763002292343,2069142770024421090913625308029947656935545,3525793482629349026009961339004,33913218945533364501317733648570495,2139382856949660222580737710208,8430247982037016193049611975205794662203136133,50021219013914941013974572709679731370357181757159911434098841,305894982708713084797327526,2139420335421424096917827360954,27585275527174011304745961651837116,3356918197573415763142935014132210390759922186361059915181462651541812,73448887790641284321686461778334342714762469742951,165507141783285650315263176451094911339,4149686241715012907255869086060,46773628212521727094350612532109516405417563527534,848831030237551,18256308063623104982791642862754161,149555675657214990214359958169142073731,2139420333945648542224044267909,85080734083956032764054125557593020808,3773383902139147591971316111753,1546306885697102685923231683514585120643468,916773624223431478519688922347700782717278486744304725854717520389801685528844332835407174067,5517630547237646360737330911271038312491253679311793428929,6081615846502509538139374814194852594941338758833548696018,11348384573077966432991082572621800070598749731235812578230010773186253606678346042548265335167477,14018946915539182501280151600656916272201768111897909649337703911202623234085280125197562197449215]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 74448982025569696919121450327522822894499955629920833801830225848271144204844758005118955543800667798337276815665962219283602506309178866610002468146159656266968394637714686621419553442505056391111479170117204861760421592593659472301649384673680824863935863095210208157611516320292893505135730006379811178767338281196112815195482044115419670756965468142107461902523574625195138914498219609897791092285891300509437152937729477895639196622709757898946409405362025352759274827653056582153505721006957491667301414747280947585250701760602310544897778935001636564191212616071840399327486836108812827326559930230442803033639974326181699227215563548120413142482485164290267552263097727762929734576122902547639660665284310271671479193328646622801333360125905708096266890457305795854707446703249857321364973551014736593857484674288955847912518863496498995124236357440007175287300296895957959312648146647247209658424981760632190249059404659093312164208834569503441413766459537900758675797669179141459118172510552083189905362221992938371335138010580944436415022622190651378307735571287306019841690215273109413321450468982318134595549612741580002664496476553322787504470258575563910390675463615945223641296538402560611517496110310761535421711338429795739257723551771279323700827814542910656018643701296632849247028473180523134223163486983796826710381600941123507999112890155755408409894862628283965167371878356130793699670132979074477750503116781376934823110277154443576281168521368870328337464552208549612952062537913696443010151779935270179852958436160815049647617941520025532832750544220698286254023232757523387971020132894323600316411685960859765293458216453931746326071297563262024399486254770609776950701242304388623398048434716113806089391114696410724508588840371484073501667978928059649190357458134285076110855845375174867368397890971395789649713751628158695627050560661216890263411392648727436600638946754097163170312192342713277756536355395717041010251135386374565255750652516640259209544170143133314078676434619450076172800464406352273180876688281327602742137056414925493035600099294822710026841283766663544573546147448276460255811541602682774462982647890855837929845096441409540552772672432368558875204061285548899011460467628596729644443046530570111021493096575762820231423123773339296083682158626033145933514380387762644494931502361115434142693678059801418208534350385954886554896867419092507482939735788472623562234891296017153412361329396731141043446116412722551241230277418570286697932119351726573493436515604701697419733844418301428529435599160779769379461509242592181427167015885652242007712997589626306817712963402280941369217608802155010655622423580485267705812118346524835161298208427557312250834123907453845022218897178587132863052240875876987215614178543871794818830463165550147319414867262000667617235135436751254324700)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8965928685381015776212217605664185149802322574,2466171218780450252984969108118,40378953086528096732882078075199364117357584173671303918951147,696981373615886674737194277122192337672943,3773381491076774974126438882032,696981373615926292446557195837770306820849,20203270792871447859847963581651708,90988022737267394242058735493074358967397198764896,78433863720403438731598630887294114658,3724005336778040008708385938275,233350577923552716260416357,2822658046391944656296631868262,23744717218632091914612263427617697445945670478279993587058331884590504852,424454711450518,20203508517256493764690409267272604,766329989535136927831131150137817668750520752507132834,3763492480381300654496773184419,646599755606322755463584467826049693603014302243134428,3083219501262656889056488281833519113758532174028591017110406207596857815032175615]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 25129099907536708244166357096609452425641413937872581783455099240306411798117329861707497832384335118307801234274047577209893109258291122907017141863128845497115421948046444742379078892495488450617191548750100339816468674578894491211412892756208365588915803517778893618022595147972501330603562615434916916809248821919188170280649313143164225438235843252089714465986539392136472837625712787785559977926435182519494583149279351851747909490188992535830945551705164122629088614245139605620233550422343410873468312742625568100067760513636884396512511539899915615257953371527196792016971943010904333948285096944594491308886234414269184308536567755754189759321787682324056999004353883463095466257630179225796406459657032342542409437583126281977051667891643436864594630189699870630372907256678142603409240169134323297753350202933468757462490861826058186395920375700857445766557590296026221644253763840030851851904670109589364590981659730495609791389061560822127514698535068895924494450424291514142038640684200232875853204632465666111625873021233904351144234513725194260743893001902112930396138774502716908722222524814922837384330796766890945901439840369109544192436428411958572383078017302538109486698943129643540300995797223741246026943496824528389281260717059459966649559867714126608549427244459938334194183026537264302030472528079665515638142929393300599319190275272941198213584642762196118316548816186832747437723769411819235250428215517217892145489896294090734206286836286841470692906055915922181795530222087027139013492374640996372308927359200718583568429474271768315823942638532575703772537808139960258714583480239903196637376893785420356003734710526869742541539889689229238972307140195595493142159002913943234210505187390657436740205084091345301143531187789166731056054811692711355864819481075961505400971373142678198362200489032997669571849332602974443396758996827441218239671852469795622195105604263499300789718645737886663333899676982185333194351922213279205083477843020865294522280370683873920772063549236940029017044917540969165256951423423090350328745126271453514168152403747300821183889728226573749258531552948419045007226919546500175415351597088194232579658677851266019129259684208065365692688919083051418640602753447880023527457479501375077721794138576959202086397324757874819479011181015643689298268260547984211686352534030788488637551311331810272205353380096316910754968596735040586858291842711295561026802840634368100073464168091287107726276883502044328745478131127385122901558143178986436319365138147391324860151031810501512625387754571865574389078948103353260822495967995290810718176321793920663207411058231757865874705746773812559820151266970768462392247949249497826401737029569953401578087149783931438319283509317145359752456155172498228906140)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1094473716477174777369065047495090838346889,268412967980779978542193807,2525703575272422441660187548816,23041728512206097356164619827551377,23041778062449551831074901324078226,23855306937966115470384798285070106722744494554490989972922636047936265382,28883389355890008649945890688212257,6106135773693434765945849387723181826808484997511655628077,287376532375406765173576178054016038670180773959965999,78930634163929300394976873112960036103969315134864,64474616915991933880304389400398536082,2416724951802412891161710173587,257531455787389685208325525,640604308373231360457997207420238574158356033839472115,3927268625224670708,577748047203745615548404275804984592249722446259854847]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5330453057030166307418791592515852737443879704708813950314229118057004820772048034650293201157396971613617448577437156178949426161818513757747045017949041406782627832481803588220999242123074198627222767207602429091987742611635730030942979096376374621527674489548798150136010070517393131208677460272681232839097830609970974519887823102950318347354581849385275931489807053424036310363119522121337551553798616534766626661973533114099746563502369688877334865749356294734361439729863201762906900335080470482661415108893116352675381878012029304998956084187448493936715623697796098457675658551318327926336038853405243448718329729969445473954810483766199016125264291735690725108488699786766961497107347135060200538738230769251850054220258707875208819122000168572992388634307256743834162669993583875022649561305268215220747943994991614332246931402222697572413687934215325341841427118521557170625794979369140262282560626341731847145531381821586291159435281668328420593103281253372165040903971090029300717765879047694062351588506933385896905031012966911777313586174222890981197689399453287407811708844941644381857570795463957316582231316379917372394742719752877172672410357042369223077493292898267183021539381872296056884237504150187188973896517627997367388888698318900424760141747764053271414792328054576608256788924152613899897318621225807999066095970315457765123801764928237334697803169408263892761043255617124163298758365317987625076839506980061892145806186906662831343872547711803702753520157622169418739313164831848056665454535110643408738725575431182651287062037930308489945972986160736419312988246258609222502020177760174576165972825292194516690548346780703661232124326609828466047397728719965667340185811052015803811119406117366484324159856292042056277225391453455919257807851659443394194442984744355601288759290777086049447147481862455515201794314205587341169899933289208562255811423209787727762842638017313883750780081590970203439134449830614406306989443787164324069018598560134895876611805964683440510286663235412844462754267130487593238445487746653428179112217997003513426417772274013058439803274789326830782152264895947653263682363339667978568735736721540807813728265150782296006764358811269497144402854188116104668552192298937959878866450395408593658850595095238250783053119667879588955439692827828117981625782961449666222318944236263287052516988601728313670976518668731979053421045981262476533424607103581760561083099030765881825158726931850480750540535971209897782632100126257958188080399836730812057499553099716745500596717948175373500177141832405730279207298142574792195324506552310836046330864528038042505295218141417986829046954463137496987145524541262177262863873191065649031192765134972512375354003348717988306968964886727363966375680682758636)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [50021218977994153236437756021334778518475539143739693708222006,80426164161795070421967032013814111803,28883389355890008649965688071527996,301058836402152021991661118,114096774723,745377902017574473667904912576316528127494716979289691,18256308063617054180519488487595614,1029115571705273314858860059543824398196450,188768388290753198237481355086936809189,106578026214,1862103543383396468003066148295125013896940,30830530399284500837729461193285357,102285156078,9545748060542812354229545000967490005815697316,420053980290981,2228514539778261645566585479079,565772501538587240670875301070069195528649485328981933,224356891729053974128311737176882973330884980306939337103558290580087943503822,8311318747097084811822147806703276338266679655024809203767410513565907583046822713370267928109055]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6518506817687787575570213933705356979408738546633457393178141757826600179244504779101346158804840917607938851628535855822089305085965371976680942555929153375322973847077161456542521268968291325512921831579522087117117385805701813358581099198006044107119561449539651066363407773657904873536976102254692002294469821786796043667765500976784414660447064258778400022069257277537439574242415055573262379750464054284334348579607913248923471734573382274600808261849443096976255264028880908284299120286609419453937580843751340170460422431309279891980391137592929467044622225144622547225547112002195431787222275909221065629220784320521567676049460680764421145356197799072039498909109433967140755861148996575069758890675696729533317514280136167886710777915864898899281177068192577015206972471564107298361330959473043226908914442902131464669352428785017906506618530307189201389574774977145525470611008744710599377562925489942019232293109648125788367489183422168378275163555258718876271082780158950378385130102922924931505338408705856545785628974702812512212525633540084217679277415613031776490536121413413283301797205252317925464795409760209541486753164907595266475721450401419073179935430385133125267386022550366807708938572463551490010661336993003430602163962976073158769853973564114014300997354059665825508095337681312809981114031087560708104552168611368933892891828047749361724652437019992919779199493055666329388612283097944290731543397086255959988123231726836094782696193532901970206485914658789385969139701500800006419429948891683781222483593991006006770649730432328140912281955245889032426711287459630747334066290902552934870693776477049477023102487760027268702919861005675392308985303372412637580922214594926304608187904737927268936870001175222370687172115710393159181614729731116298567147979975763053753220065258016132894803151501311884666880951601777019275126453397247241656247627405949002560318564321813214328912382209609314156818666251528686737320483440335421782422649181703112260834833094355420602030372913649486718863101298929962094810214971414209326454968128464457770852700682969380902112921891216287121836089192979096763946051157625852946214790648706602788000796385130605727119263526913730920551151752132710589066054494862383678664883428151352494347932840383808687899140089345002492076709298886290430518571773638875742609927140344064712229821854795480488793389728069358301639202381050148059007961893717017155014058264358440985950217991350064220962389559786813326214861512115862079732182872759088325444457919870174529121939936574288334361685955722374666703222305159724864288919864139429699371533654268806436437885244727453324767035220620961668233550078279739194333203511507466980043690805007296923840145018287639717682994369495302586727135323206066692411243824822165549022725432)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30506011840789780536686226666987575,125624459436678870852309994524270305466,8252195904804799329018182090008646193951285460,301058541308290038167740633,2466248596231570321483916157148,109798990045,899408565117150,807049588383967,2466248596231732453269524750563,8430231639177834204341946422940594930683388344,4576185047931003322,4929056461762022217013327231154458888414417701035567358401,305894982708748269169418691,130078820045297199034906254483153017204105137365451,9456545099022495701509479142151676941926834683,188766035293656240559115608017741423103]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4942618937870312810570716287514157737292037219742192138471910528365607982484912424660971715179253611214469264528707002086196008222599784649449685736774110445972157678174497803057967978621500706552695315956296741751424654633362996760282349929174578234049043966518255879770528234418381517104147354146785983375218608233143966371686637902228668888549875993190198290531142872243735560157411472254426048169253972231569910087063521300362854133356777747716280126619176764957784928998136798709569684190703942181879311481912772342620205107883006932457528120965979097153676575431679915553628538147225324011188049578689556852471212133200203767076213219104282847116162817498253697001060966700502959505564534088389498254373093234011779502389425063598220570874705132014496492461811505124682394584299378311907502152614128707265672651024182261956784959841037559884510461316849938488211479837053346721741777187149997177503071810484641333581036735186959339888197741951518233165629709323371350855526190863952097199957711566398904944527439383562543322120594821792671258065458107462650739834415715638946520420285093865111972913143459886089801354760170993789028958493664318243658335909117335222155744159415434589418630937967160004419255705695973571248705242420222606674751100064513398475812881514819510209221447645979015079403219686943457145592686177023668600381136062782157498010721667074619102288224809258665284832112379814278552016959860334351788851155024893932334218861526309048554030120006418121776614050385536884059752185536929606278655022503900196959209901807526708521574833950313679410917321008209076899314276167941908911336874266958085614522126814795893546671013121810588287532289196628913619190237269504439750246146495147638274411390266755048742492706912900319352052954731906444515118199828182109746511223234514180123189219262234601733712975631709283611150633966011307189048009223624011432360354808722107394308405815681248225274073558138116108355340797333433934440720731189773452561905673357376509146541422575015058248732175657698491833029107612458372791763857315649091059922048323503517519655507509146755725778202091373934302738064500246192345036110012259562700797484864553461856553422817976402361247568165188846646717674133394106889565295972758989986941820411611520649445833893301804307487668559964501251875115282671628659975194693794177072230699079465516076118773865143556271248661310966946289622331409510319766663773206473371687367023760996483727225288751813248024389597197754801021449415989009859767292246555796778080530515882308865558876684024806881336685166066057882853554783810155203541542379892320577678263183064252537765567317579461791585075790758300476894969394950760621949560837150795067922941350117421046419661781822397979817609193561778503041584)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1154363408836380100094671567631265074160180,37340731748964170048076,1165252451392878407036860780106146790941315,4110067324164306460788136747653,102283256454,3773352469772257303686535324295,77833928160095490973731118445965121340983763935884,1546386649194892856061639792468208933806737,301053965957243035391926940,9817854988098759859104954157507234,152341183463883870201979555,257529832185680823421379236,1165252444577632253478585328140699411063680,3387146615047827863366995223426,123350977058589920002066139249033240750867026159009957575553810203969122974223912357209070,3464762926983531580462983104414781484987478571174605894874188512371711]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 74266534653569904100942446527416066049123389632911997467287335099015070263699292508439252710629664270640367486059594361728311809855219500101852759485565007043564819794686218770115277998554443435655544909584037916460413152561423103105117359689888414547334560052552446419947398332812984442766873271534857659989045523249721199876341944487918056186093772637628412508043670119529687456723868613289791363371936891897398887545742879275320017171976191039406504708425460652881133581320085151509222492215595200184568015563217089070007517526938194428197166669186683815262842753340177573536210815787093121065156824503370422302715828293137975650194580141043180313288578397378730389501922750932183399014791197537207858496741681305856513871882774088697940511868027640882608977882011254228602642246372249870647649533968531630294656412123998825807046270502727240368844885189761696158634169955024656929166806073415805278475348815215484827878152777237893765043021334522209697173641445120618427817558034337551671957599657254885230198632172454621502313157004637772344206084861024013471308575352118786555623448513217370666027607436248806179745076219293725910697776230057058072815351905557462848590981738012468173057590759862188425277795590682204801852895177022890470108736462563674635276107875841289052619727183869401724451785979631431372651918663141025748288535569329414396387763932581220643318924734719284396006399286911194711844223556702000613096816603020743077859743358086774630331639258459099789904203576632952761595374835882664358414713125682838905411553648894699874453353498010749149163629202041795865132954233773758797900855974509964551288483735736216492020074763322014900394647235422627507404782075602547847174206099546533034863086497509952980264590368477173935874327279441117398561884197697860954946379439975229144293776706411367914459628847120882271109717985449034230436186554704745982643828708313739311014406057105814507506142945838534521082584606632942394539046868275368340090058917474705178371422892932668528586806310177961704647887976259467174408250256565954997388439238950358281283265766848426544620079101185860343364742957447167388690453894993175104717171017311812877051184435720198686316158732562087099342825404876020204926907986072310629640592976750476616107212318841291621885629573266296758080927663586565413730295220328373591913754043168068609492047950817944098501164586576455980404268198367975411141967564770085756984078496954795242528667353158231390661105683121183357231826850381863870266450469854790764521688647714926554054848753470019872054055818167385204826208337201499380714083296564445772325555583007970273657104658958260549348112294579935210466499922319189776712926404724906510205000238140632395784407664709761720989865714146861602039635729686074977537561788589842892956)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4060585995976298829747197256738,113560691748,102284829733,234558322935453017459270700,142242730050973245104148631181959799991,305894982708748277760402617,3525801946881099899862286214336,3495195780149552322,30831491156825294421747207325492420,23041778062448813420871201564533957,2505862680293238163808900162758,301054261321358380522317001,305891440375397983847490764,766329989713542884766752908396185294987178704667813073,103777901636393098495579055552788331579953117537496,78564143695577191360342725346031734601354486097153,301054261105148214207882501,23041728504950476403140589309535499,2812828269813671312264406639884,2069153403848387370242970010011019580155149,1154363408836479135297814398053257004098892,890612472096078,696981374021673500377558705291244815918420,2228552019430148689280335783259,3723878398533872666537685198173,1377606595202196621105521011395037476463970,16815769235801179931209162991737009861684503914,4269861101990126955,17526131408326701844905698900714864,27451655842929079559537,5272422276117565578866835324607394382386959883004522407303,92450015067231869655384704318083893171677215761811,222468326869541575621649812,27941167756607770567910034848234749430241525937086171087813051289958753758,78565214218461000604443262046511093033805763978739,6988826261353955899511389169559732905288245167634821162495]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 98881532512493511549904314583314534423417461376421233886950760067655206455428225279487573820865417800481737044199167515906838092030994575192918728409289638535507849102155744278621745848755572698088000908475660275992639848638379594599834525799944054725497589887216515945202322194484344214162928756336699515219381300527570770099102228983056148131189522490348140535652854672394241223621299559759175762920084347723159162051988492256274683196165317724439914778672449621209564326779649902559239540821683586654540116388656142122742514150134613907718105031792176863455350378610735217360918321389358744513576461284228317005537395711760118404066493478822547981883585405265682374090943298675041607835078691290903687963224398603658851665681359466046640812899269589916112431179064654653124725779287347476075474595647394061313622057151404639420243904096782495065494390141667726520349965654254623906689892387588788230660803995397011622312815804650862647186515741103026450143884839032757453445915333000528309612218721938578469738323319445309207978321018228371527250242592888783409547769119446314094299503315937360354632984226065649194088983689196819395000969000676832144793714718633745410745127855528003299441691048421347033754525108610749090083519589416834844434202080637533399659598064022456508535904160102536131415474354165419603108556023677868459205267684497811061621866630215900439562034881828314349790683312236712315829311505825845703923589128467047316970963901106472319218100921589793780728126591557646167650312996002985617836959622498939229585863190233106991498235026317596890226092181387651559724762399724532184319025081179746337546482574120735704903854750518931894665935081511922798974458072102375929645559924496281362275647575010854589522814864373308969603274809020124960601688913641464056531638912059422020607227674057686775478105213873203940365557423639133056948001373017860684631417589259150109930584012949811042633268907009261289138899473879971839881248547926629231593657891243901636050621732132610951902105451673273694046811981188935057316624175535106991549665070394683376323921566114156575778778852721590348306317065758123376701350118015620360733635914238487117075976003007369074837571421452981192508700922725631172249007937886390903046910520570529021036976834696721950371417918454221413496337567673843060694214432808060295100464514130903777710319604706484239351029290375314402115064124707989917457334785305907391644072529050431725924196653950623254482953741349515857701372507975472393636445675947212363518528420510212143157219603253446921902161985367863619513475409725573492398499173707301926406487803543517535103018070723992791179614588963347742117296513894409757780744952733824154384425379185186331089658248226502226892138894353970490782350403586036202100278063890199671015818499037908699582329315722054771236664202380927520762949767145969852423572428797)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2416718907173152512480006546960,15334501987246703441275731962930968,3333066186584499993,3367348039704012264768180725532,37783417958417406109470,4090301396164705704361229625120,3763488850061724641895154329377,340889143093026,4149729772638447439435330889507,4209136384905228830890930612005,309521760131528175302453032,3723874771756413842449961330473,2535573240645683371664068323115,28558900489821163078012919912343340,3763492480381300652296139319086,28558900489821015504082321543571249,24015403015424706445376282373138226,28072063238211637343650178900240179,105505990452,102285485877,3773395996563116707419160848182,302264220284761710151935799,696981374102783342633197795423546388784953,696981373615817339214514435456319727085371,307102580146509050560096060,4110115690790947402689037477694,3496090173765515949300024944448,297423793991231607647446849,114095990594,3773371817308602417317432141635,3765460127175419716,2535602259293131164398385932102,5441969898852692058144262135311491843370657608,115168028489,28883389355890008649945890688214858,490423798212427,295010370201160965587347276,83492644685,84566517582,664292329748109851069134633869796220217168,3496097431305398786334775846738,272040779520359232789325653,696978715322273208258412104823851318519640,459410703171527897864087386,19797860331229861206637737096128349,85080734004733910303086429944685143904,2109704937447094929489309869925,1109322436390870646735111726951,92082579304,23042055367062242444125924841891689,4017692511425800042,3333066190876321643,27747505066844585657975377033471852,104429889389,2228552016921553701824344237934,23204007622672750039024606754154351,2228535091960079097015898351473,295010370129103371549419378,188771228184617187231098934457258354547,27586246187015568027596031718467449,30506011840789485118556269551822715,4558058480440321916,225978171321864623303853025025028171646,168828994590458215887882316837028472705,37488107912637559482243,11330139853836081800179058545790586984667948936,297422908529501675373438857,4558194842168141707,6130718568842493719299452923907626223527126625864922048402,565743267937558036035005890844915224977952050319239060,253316067449218810465574138191242430265022917673362767964480422199766509234071,302263924956694937680553881,22068222378504680825845901152528286,95842838431,162183666145628866205820840077418964898,92816505682625182107096561799116963615736072939431,20609364655448620215353684926867370,6228810248771190926348759437394613208660429290076095031225,11151712112845178500474728578559920680766875580,3436676305877493272646597486525,696979378232311013152238152816942897768383,6130646724344068761625634053492743244661291075891631138755,228897801257053395900972837210799686617109838146806206942975833812516838746086,127827432828729625659332979231398562819779128862725643004507925287876844831049793695295487]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 13492562554699160099026270257999479970256732315938574088006509211951243397638760452237762408632421232321022402309813789576967624462413530526770831268294007932838213037787304228533839508965886917023235219548479924769164409259282750068756574272494575567785673109060436835354372035120225283551731674600242430048515143280074534252000858585427472426513649623467637525890245096019525573474495340804853497456196994678987470116115671140923316048021306203471701755946430035596266403004446179979736924625699101190438064590028782931830799687324747929227956567204512960710677678068009201449894676304345896509572743478506616940113184639976698364433662270504094455578917523002562976023306140267004902734686586338965145417083409364649121775419912010926671358175294289494712140142074344401086568576273210656775859600581534847000997589383694729141050087034612751653329425851462625591885330294948876921105521744929609226643977508204594161901403051319120667415163724046220553027979541986885897005447510184465566603267331490092363892488254758660770124118186412162548297125492139986661392158718924788703922010765413637874572580829008366355201578029019293780750455801135342330370074586104119644857491091352420376460135504191759119202155626315011383605010547118906854667056278385239120395178887710272346055617557359766171861407008196816527929332260427988624829850611293691067854517355507920356721274608461661098727488968702666024044765270472624350280424947683513985205001411094227920996626738282894063536742895594620499067909448307903302939995380544502155458414147193710455413758130850407851708831087078713895213251422659579483165791383002496886006080508840076965888438357705574695859023760839198110257638999266274687078969103332817460080845884451188672597105160440234394619079207879517378877465704390564230833863596156449394871241127388233844800852713103748626059611782767413941945596152094841976616972960073813874453843830889868102102508195802091301544341419060495713002727055621481732845366383208178278383566024590380324480582616611006143569588689452450805000356144557052655884939923397509814183818387222387663747129542687836149766026725944889411197056749263577384981326592125355235243416717162940539749309934865835672940517409404527543476927867286431716558115007984344538312492065814990299040997871308938601363154279311812934828050812216418355421950045539611457157768040846119642009822884147475437455389844795073713096623444599688501863763961723496130382525290801166185126731475377174612474275235327429512489428123619340835985343041773286244186270012835472970868723155378424331424964920900685751481920958836360395678959827810006619835324561494621671142989141414380326751377479386606270951099828353874240090029781988773658854396883809017511770181617474295044214127138194910297736728077424918963069757736216347868897260848026675277637810709570098481316095980987594747062748836529577624151600471187558046524627503698798644121814990032043954932979843276092273559291677982050123151572053802936461721291276644167548197683243188760817936889869477644418008685974147570321)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11285532896984425173868699758303814404654672135,3179184781248341435960600045832,85080409288071160260177543381381851405,2139417916241583265555371731214,257528208475795393709123856,9501113907028401423137665653297578131002796305,3733774661308308962080656795923,5223316562815194327332053017197014095238432792863558150441,637611519733867318561949762463786565225768502921341238,602326182706052100047296100437994860715714872306198825051776002371,565753135214672136088980075696222711866884524943255879,1852894180764267366167938528452586456843133298459938595899389838395661288536320411,25962752021863400093065536457976220,2169124849521133493968584681885,91354736294777814641520469504265255022435165317555,232516745433915342921678467862574471639045882104660909233778912066025095604735]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 372774375474178621643399551065304454825366117206008496656257313812003067031264789575378838137836822251804136281903959575167208909182476747777476295248095769350561485532762984309021628864776639785013361909460544032652968334806627023384428398368127585311884221639035679789404026072877119478279342871289912899951387031704364142816733301951206866248210195166769807239116368322024491574894875682091319176761792539521458434970012769617674684971652353817303350307804257086205248306554619420542758625977319531392377414654051934277124425957065557572052078662260789158142730346768922809039429741272649895141644994604703666204677122282006903255353064538961878711968703960539697650094705301092797169127345943459821095075674281787663142569300726721579857343061357610553053421602868822718010260860526437294190145883165998843399581935522748592710661390451083198014567109439670291716236236640078273751766578481664415180857390912542324233625115848387470791819913737005744794015710073429726881887287427004603231979282501676147478463391687723667792056943981509481212257870177673312122156543248077936758312734545397579723702582464419777289430947408488355849874407293837738069434920403173674637977616000572869637610615348845828918374105149483271726046426454658577824910025276687197322905262112435049514501785047433822909596309221570972667666491830219915763247271148372608661972065562002425152062163334799925207051692533355764946113298831238347894884805636731640897845528800645959215460157071445862027829445876459888764908582442664009038124375916567309553260355069368161187520428763333395157742909925359492704580748992857805883433840679031375594234385182468446291324800083411879920551512992558680122013795215834065665930433056957783591971869134645646818948129220095973612277011193513833848591747279678483273291485738992083094576118356987546726571672435396999112673296258123796879514946320859504236802617273553702756725989966371969645590327616221065989734740917860750361060005812517443204991823138918720209857457804729554041116677095413416765838625853282541846418822452623739737389264860180354916855578000492543028584489245899584544111922140323652625106378726266286618276336522633039654895691862324032267833263230590095600095517309669362176008730352992030515036680578683117081622836157711894318036385295800691094435260407156196475829314684687156840686399113913232497667221875766434318410816392604086415812408942340926864318221794080238351897730388175775369084376991980115809936126649664214210309312229185394943170828262437380051135701529384251183238204015953667627206414863064910018885008272744377880869942731748960002549670961451766671007401215494587103086639173284186220133651115809440295391124275793978774449221462604370873462482124985686399911605989377342705357)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93912765535388902188095660492633187767182179609180,92449747447384499187518351231074364658943840397948,20284826341901213770405211624123007,51428000952420306883885457007117898498559916594984016338004626,309522645683343297752050323,28884657152789593294622535953525399,168166896056930387548429288784466127665,297423793973217179340614530,637608962016679204035013215501128672533898402657479563,6204290318655522720717129202349045535820140023404112423916,12143081306994962688042807336535297843563191921157957126199817499826506688981409278972,272509346377136562042604871847391210495]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 21795869538919201410181316755488820048271931357497455614460868512341726721364743902013264749650611300322863147978727286640983860138633372963056414663536153918039867571216141325771660023160226921920472469361665490134500705409314207223965260209940346816868339517717998840813242504696857085035992337918009162946207192525664058850507915440694094300760539870459581528937012107445678719593121409808530346662120769664465518557674825308047214083699877884438925821617163036394963810718113000256475855336684356194491871059031877762889171023596259796848145083043607016853253632023303990842460214633016372819852683514613741028513401727548049705312457043363762424759102501618492179243869500476981215608013855492727303580724035840583190821278880536247234461902905842346263996728218528162894068058070907493528619956868022553189806443922845263917143750620005695799709555343061235032428640844066446059178975694405154810922135027258517958473177760606662244962905554882047765797871728797160719604389369777882989463068622937357372676905946495868363406684980695334021271939559559498809347179282603531095295189256292124619762271387878519786104380922316875627163082275933872885892830539342199406636960500136724848810082143582368973028259149092627647600918491517954262852462366420658594638862520240363760444784897733823307005711380239653335915716267858641013264284872525797728262942316417225435625195522905040589420987703690960567911718353755058899051815990171947233366596847450787363771235572816057100293408381796156566613682939765401501642817547597613252395068212215191211510942843543542693578433118524547743312665621889379324376999893073108287250381794573999395614608733363505836557743089625200768105995237648314178030922464476151976672471217410253020688959143268811911597025234839943543305110126266901579818050287635394323634772454506736606022390208871560148755935493194184369797824351320693086799531011962209913801901284630249338386175376650600667864477637004589597252783435620862731612802162301711962159496224823650743796616571087861161918046094801127630834007599354630749173599160573363760050243707908173507223807408488381520248393762395819114512772395976771723595016053148064392263150037429201624519041658542652764172225674481471797695712877830295128054458651928698062620591102025223473529635870251073725009032706157138308327863066133113500192975249052952484690063579296578949045005247393634415367594644371768793836514139663506789072324426132604692542555608319304652061724915003372132054921689543088595732509712959948486031109812691720284643851340278934274330725931991940564206004309337647629986949463011593127624416009079109703108476608153804645983631999653144178251787000419796780805208522990694057356301658026242499377718981378706277809439601342794964989)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11285336878389693508909990612003754288513723538,112484986022,25962752021863400093065538874387640,11285336878389693449488868726305501093355760932,92449479707768366709971887300609427082015916600706,5441893673607848339197087224412931291242704260,62481099361636428320364449760138636679,92449479773107902370923362208058676985730482220479,3451289531248787155617589330884299201396404961099637082496815171481043,3733809719270985422684650352087,15543226264067730318502177772826854294283845736873771567817390505819175049981604965886,30505942512520507678397196467449343]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3275877715932573700215706500357331108301468978594898276896178009340542907506698204545839640270004323162256222670112586650902350789738070611668061396266626282654015912491595026876980926338437239053037236646383666306921495511347159829355876881820335027791768521813100596964098726085180570893461968589255372024095775033824951755213369310313003183013879807162519820494547374369222218050156940496282392144158375151837924984291274456871395926195351304318805470501220967348206838321376370834457133173989734938159236470797502938701517581686463216636212763325156224344025551039199327741713415700923318326584174616756293124901260818280212722558278636562226777507843793652746494323862044647876671406039631601665988637503087504087747442573949603832513306881876051265940904424041449888117644180447277986837733871696126740824294937701534546134420877413598413394333993785569246332586677234317954894436467044626916951515285297576954881261855038189658225293075523132733119370052073300459121740207719699864851126363631669754955452763407374794492567711182304479540201599076245608375657303639276357879833078076864909835685786853996623952954724368472440213790191846893662943850830781682140529303989111241875195587046922976074997464585286786965691029025672200289578424337522456374765189763245320557633842779377304023098283153051920788455800234503018095645116216826175858486042685765049719641668008335114812632495262279726159444826916112728046219613655667359368499088795152730363726093389236290975416568012336644973404254377727862822951326411674350232699870844841289767822850063550509338290761549096432510637485174287554437991096627290681999507369252116087519317565419105620227558580767076150364776422385645415549736896272013422332590845457124607961271696362213957382452706516702321608934341185369430766729625708150154347959353033051141510490491115661612458025330859221656776714136527392718062505332367793640036537821529520310426563180069171619119879244577007492785478886617622427193175225269997017437140975769264539334542368911462579735818212158109097923794936816452132597108193227955615819830884678724395379893524038156542567474113610377594301800517438040434023058125219016154209947890476209365187320072532056421415506146780549563476729814291929812682188146121205072795788823301152775456789957907188220031043959702389588107934655035732836698056280664517248172720633093630770010352854388969705042615062778754716793162843937071694885573195232671668847466843187867727107278437972468796718443680486854398580510297747449542813250316780093282407864027007171781987328117161087651908502961947265475248183496808703021395317370131005585207005163792460501621277917898171355529362648740693220469859530494359823133677942429124418037151757314623432816533794806106533812080607313089837915440709)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2476177510334664025955381096154,168164623951661618760608913053348441819,114094812892,499231972634334,3278961418137480928,3723878398533872686328894500577,3837530919917465314,2416724952245224838518154735331,3397013861535927422446241197796,2812787166336308824630218075877,297428516934245611226214118,20609364694138969386035817801264873,259950487946228248299056875,701496472121068,37340155633507913838319,115170389744,3733781915305984538622387302130,85080409565408419114107496308547792629,4630261235785150198,93158354680,3333035376366006010,3333035373681585916,4630261235784363773,302264220284761723036839678,124972663165695978151328805160670423974511626727170,57997752392816078761731,31436747092978616151812,51629113464115747991982169418095047326780961819208858305736485,59624110506985997414182,1882542386234397203048129960104220822716843839161896883649030821588913899191578412,3179172683282165060019736489775,3723869935315049428411557359408,20609364655448620215342686585696049,86177984307,424454709587764,3621331758381477685,3367337155829698741366789123894,27747505070471805856702433655041847,3387121226720118195213126381368,420056664649529,112485838650,4149722514508196734446762536763,309521760131525981647941437,411053227160635622212382526,22717170371064847978428319687913281,111411965762,4233834503991013187,22717170371062191395060335170432837,156866754162479533078590114093326413643,86178115404,302263924956589384564289357,302263924956459640847970126,4486062474621890383,186104170856896549237907153990147780433,1238070616704713794514612793175,2476166626755372306944312029017,3981632896135671647,3763488851094742327615075266401,2535602259293131170984714973026,25962752021863400147130725709426533,297423793991231611942416230,308311062974120311470763881,3405128177592971114,420055054036845,102284439406,388084079814264776556425071,3773381488715303467134850051952,479160777565176213654485059894481499991923,2466271562870555819464691691380,2535607095586705483858306314101,2466273986773087368662452121465,30830500685095894743743472703778682,459410259945216385786687357,2337500416951015084196998033279,91354825628431690771281703705600866740911802036100,4522141853205540741,20528264790467068933037142315544455,261155133526665655663472520,3477198968454852489,26611551483382469358255067009429387,3426735308124878348801060876174,631625224876736602602591955867212171587472,771865216298897,696982038960229571456249568694909457444776,696981374102783342633197795423551758413737,10385831787686507598857894107951021,2047364698541441415170712255066095569481647,253228318989209750445144801313756426165,301056916859651531376603063,4630261200081399736,85080571874225819489404729243267116988,310729504278554814617759678,37931045989392084643776,85080734143412217483144067690113281985,303468422476689834907578309,265994379336696616186163142,27585275496949537648837711522049991,3367319021352090692770685661129,37487801590909165711306,3179184781838709303914417500107,48111000214426741813196,44215598890222930470357875399399981057046563401677,58588048203174784413647,673538884848700390495872496288537375836680875103891418,272026167465023316925657054,101210501087,1198439609895757129959416147938,30830500677838797690850598039498724,15741031743762769914179833382973413,560818311540710,552017923551207,551988126101481,4522104467393163242,560818310426603,552017922437100,38655733741,2720490848776892400,290177175949918911478542323,290177175949866128477958134,4269872095491928055,4630221636186812408,297422908439403290253012985,229723062540984056469467130,297423793991205219368382459,261155133526670053709983740,261155133346521670568652797,261155133526670056931209214,222465965343991384744144895]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2300096427865010552911507764558226975479098206705057583235033253134242967463907828572465021456898359798259701583931030404767866901721021191891412974109344331485240801504290305863901181768663246490818645608268688936704052082751939706149191883421958346155124304957630764272685513834744618013432147413405363752763218834907877156780738745911510958276014477046859658510386042011184344863321356102510583701330758619597161078462516313469870324993708432870999975237124526418185611042002246154012684909516570571920445889641454920003329364689216992868044300320003156484726255983766568505757404684820848618410500355570047769570567822693307107542862621391992085716791089521774909535520179143872199345704499030570775139961285353975102691484589621428759800395122761872189311785904358422099706291259103871366654340179617986972054918843628945384361960732623203040926627179208535614336465347417216103034465730491845962279741923924389921426925406899316282501719459212134835471019025438669622629155112043550328170893417003692385185711273263279419616505944189672364550539819049497985562487833738440149952397580598966389639873883659790255415154909430351036143147526774601847719509285355647783822291647547410168082537420530668481234565867001200838757784499974586650691612117194349221808461994535554879687191383151214000366825858373864693465052088176281412304461843922797229362578223682814858490841603498113834200659396708707773270429609005277671838815228691288615450933023613443686034457432784489584672513904213709311074971545146773594668045973730876523898891804789349241305465110311154015824576708419144419236504327217693423395403509301881756930912768580799420316277386471366944056372617933825419845065819211571664314160392111451951057937741843803723406096982612946223810399672262669547631995763152572805034269677555040108953932038052197816094259163495686576826141138388085649192612153938145837832941675745651459478836212527215848504775911261277453332209564297825973283408231708555860130767470741980640151672223666688303002267524483234509506356890467679716425364432114599765160575374368617618019656434814361835130499190661237512359877562072288208303337469297457162333706552531194703174324427289819608091615602067067518232414129439038142182422754949069675190891674301571883753982240846498122615623553432107358388217820819838886420807609964213223913507689196995482571153978709526199066468619319351363335407469027957577425646795716073799618810829251077432706632440745208235867355088568015519067668647087611415063560542901514937907594605963634569994535357753183370328513449207052463501768438901551072519543860330013473171802632312657488714497375521966142635688913335108773523508056688578860868965098814624972420887052164674234768364313741134997062048791650821142720386909409745373214832341314684875157004901946337180380975509283718672372054934938113819902956979335148277001299286168860768107044033993238695826910664113933960729576386342385152296579961062647728190084758141933505356721335163032199285255165889692529703295483128841348559287950614841300559040355049903643216713315026513246481259973565498075996466003760617386490503207899209470517125444190958064577434255797959224606672900952064050138323207237215511797048490331178)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [261151591571659518334742528,538793985323010,538792911581188,538783247904774,393639659974664,3332778084201672715,3332782485469409294,393668919439375,393664624472080,3332927621004800019,2684330109825724438,3405084197127860247,3405114983453437976,3404994014357368859,3332782485469933596,4413943290216984605,2684468648290824223,309521907705524752689803296,309517479838120816289787939,3332804476238835750,3332927624226484265,3332782482248183851,3332804476239360044,3332927621541670959,3332927621541146673,3332927617783050292,3332927621542064183,3332804475701964858,3332804476239753277,3332927621004275776,3332927624226418755,543220754493508,543220755542085,4161693307070853191,309521317409705596817256520,37783111678449780797513,297431763849446150641561674,309521317409705588227321931,297429992097112816213438542,280501489100014571170836559,280502669691635288582139984,280502669871779273676959825,310731423748648021931372628,310731423748639225838350423,35420937486735316004953,310731423748648028374872156,37487801487529836523615,310731423748648028373823586,280497946928769688545800291,267191054518403959171756136,4215815705018675305,262354761052225875019608174,3909388385118859377,3909388382434504819,3909388385120432246,3909388381899206777,3909388385120825468,3909388381897633918,3909335605878337665,3909335602118275204,3909335605877944455,3909313611885719690,3909313615108518029,3909388382436077712,3909388378676408467,3909313615106945174,3909335605876371609,4630186459329999002,3909588523349061787,3981659311526523036,3909335605339500703,4017696910007611552,4630190857376510113,4630177661089493154,3909388385120891045,4450046872281362598,4017688096197521575,3909388382436470954,2436560992923785840925771280556,2468130936211648687,4341929662417744049,4197792511221313714,4197862859295961268,3909335605341073589,3909309213839208632,2416724952242900697401803419835,2535567196015630295672784433342,3549021244724883649,4341982445418328259,4341982432532377797,3765220415117734088,3765328172625965258,3765328167257256140,3585294136009568461,309517775202445088764473550,295005056800169633320153295,280497946748621297888276688,21253189493386390712530,4630160056018546899,4017670506696159444,4017696907860127957,4630190855229026518,4630186457182515415,20852456486847069137667561306665179,35421513947490841571549,3765446930887618782,3765328172626096351,4341929657049034977,297427631382417280946876642,280502669871783687829598435,297428514592096689406619879,297428516934219210062246120,297428516934245598341312745,268413411711666180753928426,268409573888082166671749355,36159041524848068866284,229722176592764179304952047,309513052187373504032682224,180151495297745367801311475,22286297262096659558646,22286297134553310736633,35420937486729947164923,35420937313007109976318,267186922447731448232194307,2416720102963413102176917795078,262351219097215336421568779,4143749286165000461,37487801487528225911056,22286297262105249493267,295010370147111172987040020,295010370038993982719668501,285338963446048150155309334,261158675986180504375537943,3981615318176510232,2684437861965246746,22876593072456439083293,280497946928765282983096606,280497946928769681029607711,222468326815498380091076896,255111979915791469944418595,4215815705019134244,238187018189007072061075751,238187018189007069913592106,238187018189007072061206829,4143749314888053038,302263924956694953518248239,199496669594856058086797618,4143678937552433459,4143678937552892212,20810305385084497080632,21253117435791278911802,268414002007485336626475323,302264220284744117965893948,302264220104600132871074109,37487224850845471060289,37487801487529836654916,37487225026767331504455,37487225026768942248266,543190959206732,543181831352654,560817236554063,560817235505488,560817237668177,543220756656466,543190958158164,4450046854564622677,4449994078006489430,538792912630104,538793986371930,538793987551580,4413890513658851677,2720363305428070752,2720497454436594018,2720497445846659428,2720501866173313381,2720490857367810408,2720490857366827371,490422724473196,354083282628973,37928757881468377674097,267191054626490350228648310,267191054626503544368181627,393664624537980,3405114987748405629,4629973128035971454,4629964325499449729,4630261200082448771,4630261201156977028,4630230413756871046,4630230414831399304,4629973121592471947,4630230414830612877,4630261201156190606,37930739474106956165521,4630261193638949267,4630116079847354772,4630186451814723989,4630190858450252182,4630252422512390551,4630120481115091352,37928739796697901478297,4630230413755822491,309521317409670403855233436,282922587888613968110072221,290176585581998174660506016,4197618754828644771,4197717728323449252,4197862859294912934,4197814501990740391,4197814485347742120,4197832093639913897,4341991242585223595,4630230407313371565,4630230414829564335,4341982445417279921,4594162027876659635,4594162040761561525,4594162027876528567,4594162026265915833,4594091672016204219,4269929250500784573,4233830075610837438,3008767426697638335,3333031005431017920,4197722133886153153,3008763006370984387,3981454775251972550,3981454775251775945,4630186444297613770,3981454773641163213,4017696894975226318,3981393200990007761,3981454772030288340,3981393199379132887,3981380005239599578,4017696908396802523,3981393200989745628,3981454773640901087,4017696893364416992,4017696906249318881,3981454775251513828,3765455743086899685,3549265338453864935,261142145667614917404668394,261158971133843769156973037,295009779743183624014017006,32470161110855148253681,295010370147111160102138354,309517775202462693835420147,309517479982482315373720052,309517775130387494726545909,280502669871783671723471350,268414002115584923433710071,2436527147429352313869361099259,17850659863081540034744737921217023]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 188601409319968363413174894970203012946573587895158249755917580464285575892761856338082779027026904044589331151862342543275835261029849554629138841340959049858802047916971078748749986248418458278098985086280435289311231213377497669694558198908005973758457416154256170737363322697046747890240078132770475199906640478318590156967558813730047257856532135122992145817835315982670599961519481351192468359549315728224445659246132142645007497658228087258617091802108605893582972276722098402571705055894699527204225747783502107409449476267572930480341174857700893392564755387878721950955149931013446515971345294792943383029808749398775783522532641755629072260739742157724625116293584646895230607075283392381772415247407974132624638127442796486485006187008259887874289690424161399060714160241277366781454905313878771410773774188441426475082369547993750135356816124919539582509222184756521245311910568979748284044104570240200563247863913907738654567696397885153694713458944643995128129907459101203554301276781519199646416182911418460938833526729244330008082930190829264035549979368498408049615420462713247248793084613286989999028764090880389648921003314597350179402259568061314214762247904060743554960234750588314911583514355550583066064976515763403874339287932410790403774798825654336368244893126838295776307495943798886513615912287607078971665118686944420576227177738691429729480833057983231800049445237935519429610060926256109539908530930751514759308653680857418687295727388628964073480328506217768465522525585937562252993077416816681518606140027105857308313790288736626650133344484876141013335620119536470336106193872677010053437834157987851126587884822527370480863076219984938779117186421604232534150531783494907018577793631893829795596879156274685264592813168922988667147029952024149633857173934817450899567399242516239538976273519400337749616901305589416886121373939437105629352904729019387420778076875236180214923409037189168613163192628894145640471368830507937784768566194615303452842879334287131614416248599226074838189116228435773696474417754579719438443682404703081812513761022905201871938661995820546343271501075044805974634688218917323022612916352034635727525611848210468207533912909575400856000851861125349903136579176827475237008708315201259661571547085867455485050331322119484389576847402398559921875957297368080462534332912890145443675113062627257864245404347132067821412492399088646678836974884894682204664047496583623320079276760007531193160325983476703472843208874371995926881952966501349397598638429448153514375183168751766647557710461535194643272863242139487225095387456916950651224589041407457859903105221992808240814300286655889497497464902887290386804682453294726685663962406654627844655479727692860086674671432200521326147788408866660186596431831747036033987648048601730468150086497833560561640856885936697327720220801216476404834545383917633337223623979814914071145281396068774922007033608613333310244545239896542415453788038576462604268575259808725271826197097663449102847339160749708596941302163766405742325413294091431065481477266102580145164714296203316121836119895639898604220836899320348589938514294212452318147074777124637615156109231963579511870229481235147413852878980075194264638153949056644518682789347575360752235907373556240990400460921138584714840700322273996943878577055294960573428499030663893224316437054690042794149420831010772475960190506383760704425270519449148770570880829688915565491920225567608949154467456058320429385325505500772155152633167131454819400035193711875236703501147300457169671987528272731935108510708488261361518302345391946157284513275476729493686343491045757318823517517198771799101666323079776285122491358237853631393024791720992569654282816223713854402923885629369816371234993061761768849500111699150910170076926)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4143749314887594496,21253117435799869370882,228505427822304281140048391,354068514746889,354068516057610,2900637035579322892,354059924812302,490425408827919,354084356370960,2972668238117483026,2972734208815149588,3188867411731558934,2612389060799115800,2612389069389050394,2612389069389574684,4450046867449524765,3765446946993746462,3585298547746288159,4017688109082423840,4017421998009037347,4017527552736047654,4017527551125303848,4017527552735916587,4017648513778922028,490433461891629,2436561007091750048834761011761,3441066791841509939,3441165778221543988,2684468656881676854,2684437870556099128,3909557724138582585,261151591535423987359953471,3332804475702489666,2139382853850444941248200192581,3332804472480739912,4197744124118708809,464018068877899,464018068943437,464046254797390,464033369895503,3657351731121369681,4233830103797019218,464016995136084,2139353837858769817989548880472,2720497454437577306,3549128999012020828,4197788097068675677,3765442532841108062,3549265338453733984,3549128999011889762,464046254666339,464033369764452,2612397881858339429,2612389085763613286,2792555064045941352,309517478973429688373097067,162183341369548619873234062012713742958,297427630913880183925650033,9736507451681219813932044150125174,14280163384815243321601175026545274,17525824338742403137670774732370558,2139353836087882364922662498946,188768387141929125744993469801278354051,18012919081872868386895459404132997,1584744609229799866261507420809,3404994014357369484,2416720111818030403735716049549,261142293385684899012194958,2139353836087882386913431925394,2139341748011178581260812169878,27748544996928303738858237084250776,17525586576875933143062744788808347,4512050038582267566670633104495674088888311414290112721567,3404994014357369506,8787288590250117935099679050394315723308446377,297429992673582371052729004,265992606539492983835472560,17526081853240902867149067954827955,2178990888707303371058448052923,2089865250507854064405141795518,222460061232825538413081283,222460061232799144765305544,309508623383326412218053325,2179028366293011051304884843217,2069047730222722469430040833392842283856595,37043296015174113014484,149920970281085635697586906,295010370147078157573042908,309521021757150925104624351,222460061196770348283212516,309521021757150927789961959,309512165590534127604740845,2535598632218290346207700857585,23762198919780106154739,2436561002369383513182115214071,2416674169685748320179273347834,162183666145593806471013618402884596477,2139382853850480965650393871104,2535603467923658562919410840323,27586166844002296904693072131666692,31878640163052554171143,92816505682625182107096561798673863367611372942089,302264220284638547669562123,2792563836246078221,295010369786686834901398287,295010369786686833827656465,11151712112845178470725480090967668301411005202,168828994580538973929485319190997578517,222464193483646423903515418,1822441187801892629188895847198,20609364645776032742297244255597346,2337500415327485289963475841829,308311061802909498501116712,2476166626755210054181551747882,20609364684466381912979377129993005,2436534408067387356194586506031,281697426664160543833862961,125622106677195071437174999677966136115,2535598632220019807626227102517,499231700071222,309521021180690181393101625,178933714176238056809182014,28632265462632775562048,188771226907063066688586490761362158401,19798008903379895936097758118032197,2476175091302162770863695344456,3801394362704343881,310729504278543811982144330,37930739474106957214541,178938879895126626464969556,2535567187750768374711600231258,4017630898506543965,2535567187751218787452505568098,78928225460211330140692111434107177281543188788073,78930366266410857151555290707096860477438258983804,146294192876287140845892477,15741031743757899559373601225585535,490425408729984,2297896000753966927442720600962,280494994891047207565013893,178938879895153008301585288,159525210154052986288131358978295772043,4149729768505872310988493042572,2476148492572768019724531807117,17858051731749663421326,2297877869817809644562529137551,2476146073244380346104312312720,215210934650746719039206289,2416712860034342471191099093906,2436488465935303510184976659347,2535567187750786389109841245078,28042366006442390664088,32765381086824289350554,2297853680232361989286585971616,2476146073245118958431822558113,2436495719490491427129121846179,3495186971437446053,696981374021653698173076445776710159971239,83086567294417965409935994138600813482,3723878398533872666537954620331,25962128096456822802569696039973804,3367343199425580946204849386416,658843160796413394036049455066421544760242,5709671416650000944745686777957034141462344629,927962936238532663141533423825940678086687211645580217,658843160796413400084810912051251945026491,2069042412336856805467330063832050214286268,401541080409869606820092488819076240111109493622301364150925538257,411052636774753270960894932,3109834742603074130724181062614,2535609513437371627699254801367,206039913505679740117301949739347784665,5709649635919413243445451651180119463448064995,85080734083970541349863194389841753065,4143678938357740522,295010370146974804017296363,1584742189164767547331895407599,295002104780443966178604017,229723062540948864044315634,1822441188097977388658890388467,229723062036479717364347892,696981374102783355932857712861943040979958,309521021757150925105148920,4143749315692901369,2297894797731898208273553437692,4278468282136083506145896510461,3387128480717757740765258494974,3436664216176467171198037079039]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 4625617629825306566349068881164770018283364250851304290596556023834283832920505910501844217543423921477983946465002946851407026629212952579094753519388115458594218976276647884617341902841024340027530251897920212565407030590599669754284684417862882580267278218374912192260329500831836551043082685675688730018558855873208175795607929813475709756685069260387835294088985944537070033351364922735706765969648156161391972199772328865038489292949467241327455114019266056407442353292499465353164833033062111305806222976192160286164165445681246349001579082119216898346443682523339070028008534571547579419573692075385778273979166244661942359632798028357281210565675393598675128476643445363209275360474285219752046331279535990991192862947241429772029885103177451556009109987892264229476229940354322434731610987027774719537671034163524298002834199297836708880995320124029472089395784623290754817678067070340325473701419519699839653716475529183401823751342274700445051946287817775813018040916365286798248156142761357984497969190746741987630478200273735700629180988172636336160726733166615483344367578853687244427882544749000181587992281700327301495166702939002064491344080562874696105628889603435534655592597375011845918118810351693643596035260463161867673709810076630425313749190914463815373705814882245798812223811108000443858353117001520988387708081258264973728838868938283195954639180792559171127958938105800593414439866929296607981897512997562351129094824230333613104314283794545518072748480297636525503489329018982748746840524150416994744213261347625220010624377613592292202998122751767586083205341371120859279786161880748571107007591307709366658070337176662441735340102268522709046375270666765567632683240584982313860476447403215293276401385608848964347277067271552809087800904757017647693454466485870576971315812653712498346775104818766500397869595980183908360846351134785026742647732744911636323470255716841108836161879522674320878650821211927948650405089131946253411800410093229018454814178306558129121735812669628476183361569102761589221302456058287744389989796155607738668149643576706402802296640265153638832544373912490486311187295421129788571983564046665946702978284726245305497017350187931348464654280200715520298713929144343721446874355316792856627301926678833872160857652851892917074719855234539173641872828411863558849460891492075005150574522651716661528280523048847086930953560890239538123825477150280322718496169804172228223114004914795156831536081226047960836885335572627249490874642916156974923596886669418598843949918323733152577575085983967210697114448988352407369199808037424685306262550689595551215650496718105826405701115158351281508221059228731987245588236435492995203212307587295222634482783080557777880472193974876129710683916799489526349050309316662965432690687096992547678333830713320268648392248384230177263387053742334816239969602395121579924721544388697201796761988108131236915382754189417431495680858292765478085306940268104294323634055643028846847939186510412779336907560154597865096750694732006785090711471831487820359746550370005346743695047395795160696665954250837350212835834994647308231017021983398404265022719229993957709981552216692640949333438106554471519800137422125039290596809638526338416526216930761180170281109998631228127860446193359751048156436671524643422459677490545752690150212396701084228744594454575139379795748768977440846959842508477436472326602161084758045963511130315634764231622517992210592238536080595894425449177816505433998570)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [664309612308520435584188337802003962606592,19960307793079966421883437695448067,27585225980556744479288755055539205,125621457541057390981326441990794818569,261155133526392946446480395,2436495720374529804071376499725,20284846164660239535033371198108686,91353665804548482197501994705433934969741121598481,92816237763279474909903070886990496954412851704865,148224256190512472053717107294480544807,180144263309304778508383313,6130721554323312898560341764816971366603929473344577909939,51026413623781551580236854467420187196315337707304488121840842,228505281257153611827033291,2079954477524385418892702135554,16771233066994877254055312646749219426507830545,27893801162964419097874,6130649716037206944691026110443625238607452060550343603547,8344701690189484542787645148235796582044983778563293984937955395570357075044916437484056250987913,3451291182378142592146235228865401650898692178979423209067674791228871,931803266401320803938869061032193093069681992844960733398666553238534636625653508837410963182435146053092,126335462956445099670861244007232668460266604673445501137913165820521247532169094245561846,313028543287135668216286497649371453145790963160445300336533993260347510666751]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 97964195381838756451814773633587366965280927729696730539122641306644533543482683085156432976739720174170450865919867505956467807714992536437934863269870349431338851890189564206599446707313652048011603719250550541866653589776328406294792330921922055246573213732540634510204642481592096798802698112911947675458135137399376184385124857965321442174424960581971395677807273249991061297258673720408148908148700155239126036627098174892037029501214352588903702480291202572563690003539320729144340750403451586105341374159331669018725109595985355099052624300344796668668859907750267625677075820074184147175872167715571107792040460228561001014498988687441942459640339040367924035963122551361206618266247729308614015656517345690114556088187348778221943970773415684437735772430322784355011062639704990616076019161434119504250646656850406424987925007483188899684793865390549252612663270690103278590497197759336049386167161993319366794600188802413284648932291456762653990879161695748528681998201126634401091100024316095800839520154872291093334360128934052340804708509717415431010751550403583238547888314283818045104803851306795932928581798105473320807293477547281494669548981230030952215786583209658981129087815608562806437115300125620139113970267372249249792106831802361812750449436194813374155063061201416796784706343956372772975909530485284639275632927196008085516396537818582399850680006405822179421920214922302421618747785333724278233697031299733248679978537083128982829123741209701483644679347280469723034638824968408855870459094205106597227295986398550434779532004439083051582624222710294212564560711079426431058736168697445574436420540276566316725423627512870342338868511342988382423478542489542730655463615727569662445428493972982895019539970463380849620030121752498734439139523227578994160633419611044750321335993327898586127859039203870752296814253519403741731524885540588171189010396740004815861701250528301426171390334073133817244094611719518715615437128824248664080959835802219614229680253549023485207797417153716181111211302192973706016219974444494610765927686710429843453381944952136677606226623486456145102596121291888976687121817436752604505357479200925689358840052876933253639130523144925625705816480983896037513675431585781014164785197247374749822568052838652653783219913843919800394841204468562463491456813044309458752607316762543758930177606374362055355262999265554743750181529485202972312337127459091844724213627814445689005449339106521615768791919861305896337643707913240389488691109837261321263495989308625507491576346699515391426973824582483273958703806462781038264130043603329766164464194946246065405910949114492305339551306168974566906409129879126232562226131055798337124281771499440132056042968122376064733167166453276412538153636095562511879506662152232083505895717517182136551605729928480380196600865876069015360165)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [186106929581523758402573218820060296879,1277705253980586168897874048693,91353799538235617821036039045241549201989427967796,17850600307757966787800986643511096,2416724952245134482810535163705,658570912127622102469649132745603934163392907147491138,11196188347427224814435051860108230741942253392,1361275699802445624652775706172607444203345,80757644666590385781883700554162825342597811058529,1029096964136341091754130484923978490885993,11330139833894902524665541861639398817915352945,5709671416650001142851156340109729411247257460,565760808276674090901424697579722107007761227614959484,25962752021863400147132927416743805,2139399784124527906050296526718,27585225991437814779633170419169151,5709671412661100210917770736245720640689682310,49419328403048895595227660846162398127787900707164659640842141,28558900489821458297999870747522974,28558900489821458297993273677756319,5575845164728878472368029743457920969540777891,15178923971919759191735054688079418262115892552739274479353116429189758286915246372863]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1942886273797990759602776256501174826145356893133308165830578370725339762012095966674040853938467492385996972698385725781940233195113325420418000437279189274542043662257268167094764237789811850737564315382943692338160662080069014510392170444061337182173991834908681470323701319112118776416745623520346932679632598935026923520114990616900303186418505037632039169742793458097738696655165256992801174417488344416630178654140622178029617456374151805774809602469342783159608841124738459373079935218233780494593695901714756110694321624547116885229109195859035596751442323922315609532247438577468713552808873244751408479484832192877395367165263172852707743662254213919814611132099857130211712708276561240122380121561074868366699800492951635974926633920608174069564501444588596005937416182204683390473080834282431619526557829329987907798335951338920575198868221354692435561289339070312569814229229377944308620106748368574823947504192780740991063593268603902492353826903938381210306861153756095815908229523196913926494875994841274396143135209875246383560690531371447797022637967471289477067097400744871035891178302026691926975434784290911499861587458832272960931232421269813776892018790651635805252915358675581004701096754779941489582750421406433108704169121345076778137094291538442632507603853528461063072222840439492921903987366159104415982954175474578998639287048555408802314533385455536690956950914193860902885832302014804210481137214382893707913502172522626778083823410158902340408433005455950306708274687964829856898182718723886728108623298626849332411537325756326548820034396968163948110786043515937427956917063098417319494823558149943182529551047731989576435884140872648046064181878440431074351598964656535736667622426385654136090104729056660549702640745527971028746313659249089191176019581376409295033489187182923305909535381226571555860107860117749897030770066235832911317015173091504399636875406025115459696224429748500996304580971775144584179605530042363141546800640840523107376820793033874218058763742736657960802039973584900474598624087917483198324009046260248922555542715396578264375927340003702989798590350858730403185743257576957326152038763526424443830827849659395827369319044729437183118828795864000625209954089035766511066907139349474716614813003778202429952054289101225669545678304944240255021037062670426257027184696102279853171917109232272632582271416862711793901862397535557533764326873951332534639591457727434063965089450483138008442120268148324279067122124419151200450916159323500834885841371994802893378116368971555848335137670305783118145262912492969462998537718033240624803997099421455731462184905760909240795268882551400685559146790864553095332339105018345033510664563130546472321107458255127809180517257307933476551647970159519660332726412830739471603712876095406848011221336617)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [148223850849382726073938521484552812580,243563803300943984355075389198990715025913266978107184621481015363,5709671416650001142851156340055648820511160469,1065654660583941783169302382487143589989738404900386971,667554400483956433528044342281302385632611989871049134,30830530399283615051713956195252657,667554400171397548281818587850926151958007147437931006,278483650671412068119492548052801731071]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2580089215585588256408160167803054049348082933002686686666346372553863555747278182135455835148231001210474935847704656088948559253244279702911550710831691355107108091717195020503687688677488315682301510678719792862265372488110835716855385345753997038306186178876075772375594353485304992294222380922165486773091190616161338998638788363095172101405096091817906500223631880851486941406660254981529044985078027361695876942611373648571453282490249827018569803623393928150016388396799060026634058777351025714129201770202746041199407133810211338772972657690580464231387866543379157389833925985942832773530645163798570881653549343068064156697086141063605224700313647809285244879198003301499369709544923797915463032647955974200565528618197448192842942379560993346475075957543303884918974829605928961661087901702108220857049047502856284648882826280541767892913652277378207481317042645937137878514108474491759696092162510911831951563036102774116251322071536693046619346229494519525381595322038314913326645187295028593053611004027835528348922440700544510372065028937081668085486781391537680689266552113974386960240639396240230764386288660777758164633142158497495199473812350450519793042975697492965486821081373112106110882537651228873275635818832563624774809205230060909654507455473339063786462554266678022816053170432755014396642287965944673883110416663635031396039294044003990276923572183867486705894425776710014007969958638551082838129085406853538416204785297750199709133255857003890210441924335270765681746126741816227766851086761667195984643348347202992250867880770499008737478068791144108933298852307201422218293212142183330111526352081990618742918779737536279384554498903407973239665812814212389792664960998739616007669118806834783265906579870074132023636415625883944999384339290109821760371845111083669662328101680697526192269765752490487714400673143268921924624405547244455506445008000612630526192432338266926642968426420017243360888321221625092531638000249617708503700891025866764831275898245793942402041582546098043759687746065162400476207570696498488604198015056793568146333892534502153198771292008526060609465083794838585090015127438278613268247035280544776231306185175037593107964069136058038195893701206564821660832790347573499718498198821219364948870340354220196550514848558905341634264286487520546055649494837175690947602970046851549984580833745490879936713559713747740318713759471587724536770046859711844553401921796444578597766428537437150226895640826418621034697284059777175077464590349738534823214006149260107238150104664861771733559008677396067857871242746369198635142355469237720408069062857722309648036720415466473411329578136934912459043574296037303904326468163331934362898349957197665691387818040969442745001047436841759962762077516537577384)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [4017630907097397790,3367337155829680722555200912060,233961733627738482244489975583606848319,83086648750887061778014614281056697153,20284846164660829830808554926553951,1203382680812394218762558493709759444433816,9947335722616278166372477178983297143054187480,27609991766809566533750072646520412724356280264550053243844051980388318181,27609991784914336372544758724699441371319228408422642626790296978696616959]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 4079000968574487477323786455197801874544448884504544777902119047456338303834268710655942455944878249195658976992897377651378659528521806704969338198968940398188422950338092259230255915181874558381863412246259216681454213586027512713421765214274751065055507109380322431159141166655188418555215798903735484087815271605736532335432138827998152698067054206566881268309514349795933538493042956092080317179191379197041561416375062137939527454756947959947169362409554262153223789055195829670939885471859766478153414934923768018762449566825102813361247582518973162480505484482690639440445446537903632217166577295213458033639285968712553833213539524488224339629388045550617464213621876476253184666956463526093817540004361642946209339974944620975965825844794825165324247439752360554177812544351739877164409644473343590679747918595812324777870452465122054578839041229159559590057268276914654315095810134409920446699068224593584576497212592676603096412721220378959712412942128520075537818397800122255316144138701399732305909330242434875938649153313854518053224065896452609691727115095170060574648969934576411072857646954545155539271391361237075047012516069271746148814424358896105046238819012792818059694617806588492438867027903588402872514765583936179580430965822391895765101521855482613165597705893106625038588839878180320276342012986464553202521814036329440342858914242814845150077676329671991602011358431320018966477635039772025117448750546025646175845356224474420196411679926123662785547819922946035604998594490003661056295757253812683728153971002302297356483250207587617601859803818024419989773713877073867094427094089265737938214766412779294298016081166298486447146906653122916816538056473811135202132865041882395031887154100689343148358530939679887345597707830310923133143321678784593050188807960004473033250546297211538672350144510529688421845178888850445896366583914010089541847127778228189523551321894123348166685339830246037964459067856473261667185095099012935200653057194463441258763089511482468034766769723832952796075529019404736518079316685107797345519024543986728920411787875301674382850633585296275311977195637575516617214508400256866110470695599477752834778435162263466858606304101520006027144628233581166571775821320907810652506318901395757214615406760632050302494442691647289243501092016603740048668998163173911987117410809344492365907139670002198820342829916874107597131868454300270295673686964162594706819906622621754577142655686960307418232919419390485830903071123731039709681869603526080544233198287622793444335904082048706425486685736255909535264567989431046285846922705206149608070047047462315646929966761717402772252693939905159217088938943663127554395293680999753859428083825740827913188479880945509856502609959072043271135200799980062173135867106177095204351689152640247066417148603754999748507800185650098556757476733)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [696981371668507914212095915235015677459476,163514841322064001615516551476487961621,17525824338742402254932262418922518,17525824338742402290994052840799256,37782823236932497718308,9411969098237933552444262029507622,277818063226805820840711114436973313068,85080734143388035129756943588486954035,1214274380202182393356015190550221924777239,3525852721765523714295677992216,25962752021863400147130722219244825,33588938105379061547684676461804830,2436534409838815296192608746783,3723874771756071542481411685667,25962752021863400147130726514736421,30830500685095894653653886359223604,152732630772486699140512843126096115974453851209015,249905248999747462091212986559145229627,225986365603534356059242272708207721789,559522575804748141536018884220466180486897834610359520946165529923,3723878398533872701730917563716,20365738084727934642526362521582922,135411646656250855805173069,318459608663661653012626231860782144798903220464949373097508750610098769509716,16771162278956257936600133271611573129131605336,27720406185596942674544997339953476989012024819782429819713227570019220890,27720406193828282846252483773692389197677829486147870598623600114685361563,168831915772476186308621453178810940831,27586226269962689786492989234658721,37487999839433660841379,60292518390499686312144786098670588213147233729964,5575850607916872214105294131470761213943758253,696981373615886674737194313170780565945775,85080733965124669472608123210735697328,2047364698541441415172483214561370580336049,309517775130281924429921714,6277766274340744426680323934445129640726906422510880734656,680645826161727568826505858970455012163009,11195975966695935993189097510736270220762168782,1556460615447779163958407269200873146359108493004262385537717594158266090047652216398385429987,233961733657476848923912096421233212903,27168563037267036228587958573512681501479075651616344222518685266170789375]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 83635602184097775694151838592592753705260774742976016152554894784889279605320460829389879091377724375351498310930301617516291791815082466523143015310548282774791711388101220081980948132218140985432638532397767870320679081225158189362585412861293937605580812389607155709553958463997966441780576788073469851879995890498870185130153166254151202123023420556885214320494333461582136722225192203827913582923979714282126532536924842346182566087607081578336032279299727754324701305609931212649690721125531632887406360729163028402711778150266311010935014780970172336147929481822202167385038567281194814147890353793830515225659607450367326361900299569693669226011863788709113381490869385340292797959582406504749234307941044033193008445682479831746869638212761668610089090255605303637096981706893972444755637890819784721481130745504381087787678918167017662596104311302664503315498879548745805030668682370441009007428977999757266994513320903892225777765926917847843800506793930173046999484955136212327799172623585699060267526707543035863740295984215356591659358801283689314890029603893742007394933470173200955398094466177506836112265970088071335998253654472931077100536655149688353507480954350735725109819788025799769669961522097972149445695472658251948708712248609386487723466512220682064185074321712105170859165060634209186965749736344374192755070923181303983149414816485104148378352280276179772524854109270396555719221835239414335966102838196883983074193556853679950624770290677618521007856939748194619779992763387159526444584433446962926323024025808664903632773184740808367325210564345767127555306452026479896745243856719131376470024566483058182940569796148093223545172489199890907360591763665912190342569293752665287251854234554633106658937607109366634264836546654497713934833758791365554008043973970142096867591248632154286680164938050559042476734205617107201199466950041426266812469717668380886406656049780434935923160486742698925804406151142208018305427061150123508407836645864460025486423861077881175340592689567802407936329766132886932134168907979234899732290367308771822650010618582147157043676060460354359721138733010060511766087791153398308052628078105123291229436009720898458747541165917302269384334409322608810387854380865679113743554409476687089332835592414155588709234246979500570939385749779846287641244133580305208115328854303451443062875071652213129803352868392636406594935984015522049511695368317151257226793597888609310179459303663224448664373711910379364538209443355524991763579710269578060984939900206492299775163835543111093335931471243328675674707737255371059431698928843895715862673730812204572913524924702476845649403782860236022033470683534128380649000092275218714947212495435094027210925057061821352585058796958263630035206504082807153084458544448860314831428963239589698270807530107562643509345180820592296161776476534592868948802057374773279582722158806892)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3316474980135136258372553536805747253598519977003948269348222665670144,91719085701028088584868308378153593036984118328991,22717259502745167768594296716541601,22717170371062339221214503979597494,22718745070691584386488228943380152,3370358673372605502749707975615870254144774817290358793342219992350466,261149819531122197645770499,811318243473522030810530483915162172931845,661556397229001856753893037903894067314513595471937337,22286135002772265516858,661556397229001856753893037903893034296845467737046873,15879981794533515820307742426436327215754821467,1251263173506586416950457387081770896923989464971132777,40862949083395161709533594812278816381991870614160139077079310332271411071,27609533404930897849957691220620917091779427086561530077336528383153979359,5069032782589228113329201639762859045157948541891077306736767511740394,137392171479122609911741016534208051672256629194734,138919254997734187725896384791861542896,154207973454220345769932947077741690865,1339505604661184546703935445440079418114036,11882862129744545200504504407346485293467342274780751623954707805541887756442323204436872839970815]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 26161612785370723727347879114812192530629116906874841902528221789042296146295658244736460922975732001070573064591491598391082952695542425733100152772007594130191491496849145167124694491358025548004898219632967797260978519874077319373179912440416924990369512126856067870360106061754155740797972620610910100566836884713310737346975933329711098837064528310792594057347476045597353683658794326510323208523262179655447376674730160687714987516765562174274710411318195796837466514429615165438219474565934426252474018849853128529599979594378080014425698054692775502588170546599076364385451468861001396205578815998400387231989324873450952363375602734349728780674319539321593351484891214895039598669741155675342725816636773581751258432755632684889477529849506675523532182367955159485143871303384291423866329779046779516617567872464933038762217179716697842422270796372047644055167125819556926421025096051459242597110186744271340857860648094251357955424929326623272081459290417847484806486783590190218077270872161258417551293818657071395647340702141354143701541861471702450630834055686117214519762653554789218220575361855027329412781913281636375710760162641838063179430638465632242042536959375534915190952074798826126346060723271715569719215215405480053314193049018750154006289922934044511456263342075567274337667463048531038351507044288252502421255733793817820185606856120186750078803236501472174575455543939301346640114083480372498218394630154313224652390693432168674448478072776408373538734022982392595175206267618024792699229221128991164634018637106844128545098936943417721686742807029467099411030214447600516280501030532395544239250693654694763897021803164636324584778456069457987332265672706018978463211802086497757843586876704623806935277542018146070760684700241583850645035496515275698142817506142239747648648831970645458390401320904753749093778484000909761368625020964085183003864692339809001045333206426593607689182535091982850733028267308636629097263857255253311338176083650239272252615466887186917352890296072602659925330544800736060492870018013685968331678341627155166227220512874133136900758635181091224526722112369820847645393668443192129801532140163728727302559486740321177430938099206069064009843749204216059512511649717057902394255836500905201955521349799669690370378041895126998584907898346783654969425458422341098345168874264857316565027341207781880583676259407761536685764703324148729511034929193994625771822393122690887774241082413205477725465825883877931719470047421949216229082266343399001818631826320812485764727014980021749475231897163055354657463340093553900547230488426489665435031844206685280716569495027532572516355720338560366497076759089059046264673340538998528892657021274690199774427880216418304751589964438383690507140570070609993293201128928745210156046006881512)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [27168266497592320097378225656144263770898658983653474849910027319121690636,9220229571188796031480307973036833350232907184021672050706,1532026132746876463427165698377984348088345965112199195628993545047382911329562903752712208431,3801394362704543793,226643515635064081814010529129899671717,28189417497470398546086,28189417504067468312743,170160656455580063014308031175094223016,3367337155829680722567013482730,309521021180690184077525252,22717259502747676525808113498767642,154872100555402587920392353343165186357,20771495222785949273766497649705270,3723878398533872659940615438702,12489756810135183386921075174640556601319768432,27666078314353346804657633293386098,9220223580491443479245293140949461276174195036340749058423,18662055284854800346314670873035128,9857958513930467587085125206833553574351257977,297431763561145388565315962,696981374021574484518262366723199750521243,226643515635068917960173078364897034657,365339980148761155467204681269766688651973155949703211776740344295,15210284363557081751433864475798587059782697454,295005056800169607549338095,585867923256739538427627737765353032436617754621066509004544328182,177066501148343917235440341532843234799980138646067395321036859116748761099692830696751615]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2555839770844686824774628920366819850022382120176702986737575322774606653572429472721043433983766997915713374209828979353858698499415643907096492405665019879511787031194364902895825139843188448416177188863101250106943784885096844334479613532112758488261531620008456469741573663494502960509231265408407958787361424621705908528520036295720363137589130870751921872839545821518176132808895077491462247996403507796103051768938226164241816619242275563865920746599233841886194531882225626629853484425667466242812382726203451424044534672894216562380329526184295301239520739928181253763583079137760658218752564481129075595235776484512570041263656659512873514285352565514397690827962648956763204972799110209345620725566274273802494111621730173660204168180934475952108506202336056792387814926211448487391334469100985849829085537335934218983306491991644501004143683613944327910522901999019131842727485413054538923692121779742404447059312162241043939912509989026562611297314652732051176763660243325932952427078304319591924052580721970033278122289095277574504139745558997815039543152345855881691382004932204967073037717996364993539517166330225863260605885997742954145619685753042478313892938763645642681041493649218817401045880800766780821047861694691253931175687351530370196675412135282593385764891071529240864085574120759914897116415169813881655705889293969453971955794075715219548777593836569683431194555156848361591853907084354008868309707732341950018059776302768058146585032467058116498047377321068698812372522561823155492640241706554033785909869045369054659676245706608467656377996582193333030577585361830913719079307339400106810621103201762783443676338491865077434223525969885510509276438799607108665737581573627834363272327102174303173419341292705494501368262189238375368967823509299654317640338656343941788418977027497809068208431386700202524134274773177015809062208400660548163543365409288900237097851053908992321490281142907639773713775264644169840170191023347514520445687810214044578231379453840351901008833681078525445598202557619969277543893849564269510677972252264366569416403064287525623787117508913964285004729947263776498899311303446630778610449721174447723662339792428086863054988660295152708426154567977428885652650448184354602650901224609010720436691817785096425207391995057794166068414097447877271376972989765852555400707337720426758868952009379791125101996394232764757307028129324107333930699682776984206535551484953355417694809276986420789726394611389544590585776607709055036536958755128664430474460167757446657655233336035360901697647192407503832128098795991202135739483560514139558286507500325318398955625441947687580953369522878776267398389049612573908569123530357869344111511667422250986807788044186252764369601157044255599352330837115370508983240487396080354199865264272659907172961435353241081727278480519081218109082202438355162039649635973624544722683324)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [17525824338743288797556900444783133,17525824327862512762418746350125598,9857958513927222163858008767674636087640113828,1594617904185199455257750323881,27586166850049729907865421857047223,17526071955766693655895286481699513,2254115479218380344058934179859904699450045,85080734113695608074202036423965164223,680645161547690053823503300002206146249410,277819036911230695422192934827179557575,46773449817457150202288278379852742648458239722185,4197792511221351140,152738340411163126182373673981302211204354885468906,22717170354137377494408116400964331,9857958513927222163850752703999754288092857129,14273816440632000892361347652836554350779188010,1851300255504838897535203220951975874675502,85080734143412213646149192186953712432,268413411711419864377475890,19797771187452755993788938393895849,89161457835699005476215238580452875008393046049732,2786739301423119149974822150944611653438035814071895340946949858442353609808724947,1823252310655612528781147961253248784811597471021211948023608525990085939029787647]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 35854075973654926727850881435903356249040487729406376027925015996204529288575441538205695663174381740127416758736439028343443248003169335442884883562060745189075466721126493031204223085941788802766408976631764703559782473384344841472842000743306217980797050644866949824108912469465142173217791330785350876412078992536930314941838686976459168890033374910182045916371708867160369819598140783667173909133159824047792179813422343867932955568479246846643138539707187798739512835078741482896829857853204504212623480005141564302855754273760636440554706340814225614293450140401874358906243558999400385479698975428419748127692741020725467758552109697489109949703623497006989442099750879581844170461851855399168987925978305111213314817054964654709823280794408316115961339786840755010775826743981583786218723151598113066580974321062601018373619243043498091218721526021946251071604861656319999770373088733289421791398734773752164658345814325324169559024610874283852585117963173988030469939323229393660173688368192173902347821154504329808322414097270634251015608281332591625044332328357807245762406453543268016791778246984215062132107632921899039717424071668317280425738223682171762129279625359545827207460354126113420103250378985328546253673153789569912933301429771522850800142639314595833683160296632219735664875451468518951688089340036932176224440279927165771939675704866139562790126080245117850955336327064715308324110691256665058797290546153256926852020885853000542299892439950362275706668914338795293373149356084758976838905388336729978522176895955141131160501820012215286379672771237485241460126185275157660886919054391421440698999998199915147023909008135143073664559242979814534040980311103917629977142543028074395896565014861488651780855203931616258587177237509906960961172625176457077652172832514768110291240968574247891988339461858383947842337602019212784448284736414004132722669129878304587980745175179713154887224734606257076960574848887280936794883701060670912531652396577391574117723033494665887328343451667572310484662986872694359611299415216575984939655713861789628482274327712309102562982346910287005559629558755877419528390056458771798544677704899066196776807617531834230417991750561018245729679400359488595798584862795796484805821653949432673251484806925174702760827906939400746526455797678469605141618032091349118186202463410525081269609479975012498530194214662232319924700802567589171341963762506199977206525633684368602443070952335700649993398092352185442904600698966276923228015662580553071708711482011699243096014497166802216779807217804197785065629924931638502553416228414165846113055361849151174149382827100504577921907698938704679562507685422467010359859382853311396073859032189541258166590659923429708096233529936453888953883530676960543774981348252540235301504391984729680012356387499546568798424790038562260485)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2198842668740582103307725358089,10142403234181880543196274068440266,3763492480381030438517520352459,3763488852275532122114085504230,12489626073905434418811986734981910620633974001,146895028273955718694591233672946304329,108161826652748177763910803141565840308148399916365,25475914801686683556469300731495758,170160007675924376237526774384375383379,2535567196015630295673858180438,43118223706132836927694293856126585830483855820120,642511601837468697543357221088858374554970,168831915643662700091124699359790515548,37488234042038050112861,146232605608267497017718431523384608095,23041728526713354999679941834589536,3723878398533872664338930386274,109798606179,18094048763823268047074978915698025,116066324010511268015687018,32765309020433084532076,2198842668593530680430647592301,1852886039353862235372257974472386453066067684423171165025671900210546657586726267,77102607424233405043530158573735265660,1208808591519449011552031255099974980748698,422939268396993674006465360936388070526420772287688108665406637519,4129877992899001440315049428441,3179140042727829389192522024410,730411029169777508697026234719664538043951758789494256,51427461499021952135520848700080589619864715137898737719461370,24517982408937297181476858411408301912992427948198984416318324231409124863]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1666111445357915745666419896931096143005873007022721398500343871611316127767747980551501277036982530247438076073664127222888213820016846700144467559493465939785284658888683706996642722481234019051828190704021017686685762968520169489503737817055743975325948924055676591003575241020985564635037265999597449328941130215513452288414555370303649985190118789690679859344709780917437285069648819007618673913622968938889775236424291877642840865198650146935504429811232424950681107843010923098169851938953980336144149160749003287033448592395877327487735743562514678143668226804134572143049541293961460725322179151790584271634654551451738996849925126617101717344623723955699446958532392586303541893439772851635702551434038759800985853954609329957549648655919239504624858854815707039225900537558069596029855336822255552636379880475626596579403497100843797042966128866432463394274363279350761526363702446519351814154678149018428984873688737467536972122776908543449531400699720219547642621684226693985440259871218950316469843096497408408542601030411842530104069007077516196087538955787880020915065179228893860375059437427627814955146842765076668561428795214280961673490920472220907256788001950566180041116826335353838532337481300422060459493186682278541023829632326431822905923772354106641854120973301096982229679406276357864326873875654391762976734760102449778224253604254519783114033127243264826863821654348137618093501891172095717012791174318636093665686248715006807935113254957618613307516653278985569342578161066906884502471604586517351009751318356231597321706172194606991720685115361807459020079207412794660771187433728402071340413880319490634436724633394109002612495790615984909485397812112755489544984969478687183933474458086782256154608146072983470663482805862966972168448233947428026036655112308022957804704327253702552675437126197507910536117235843209047301357548664714859565945848097754079528114798757131423738947250925968530044764079753588397365765191456727760615535697243846909621306349845641050060797906774339831153778466386420886544732854258320783557086766717501079792231397385591981788413005398383074760970041942802420397359249786523000502020553460678487761659646532368481954972141772407450902817684782763783277673487599983740736855713571125730357714120514126102712479250319950001214871849080608820576096600785598364337389071638997462064270142957406492579041592887006837323958896041382683561210343043735078442180187891949256621279825984236608007949542754932129422485452377461218295829129068884061823387801848388388198180271488986131810682738516795311597894197421536577028760753298849007822037396176049176305233835706406685900409172940303643966082272997323527722205041315970265514566115505708470405450851725119389102788201646478324344838372315848403569442068723693243842271992952347065747391653936921185046048224200319734082436952068969242115399509575011492)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [295010370147080357133567549,32616077529860783916607,1203320871385814130252448921763134007035460,5709491717648499004146497850774396650685875815,766328528033336205556644220392583565254931512052827832,265986408937913774173275856,2416720106505278036321432651525,3119756401822760345730691188508,5441893674273192553352878340529756236103370525,295005055827295342827358039,80425677383954910489389835949913556824,1029096297899700900101057746645655575513027,2535567191292543236859000276939,2535562359131760337400523409356,565773596371502694403059751573020610343828068693067766,78431835192207130394805684115539183610,9813504025515510795574545485485292663549478911]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 20844059011887400789350877015638543848889962658184913348932568666726670077823497810957613845917811806692499127959546859582872663269633177921508017935258611951244160313096552118347660039739450284426205855055445785043847888621635142812155740162456664346826776273745322208177294580584684154533993920514544117233461237440048008874677359461754140504096994635098311899816303011588006946406898785500121720974024658681198199904306156582147714471114146248562771427667156461435422009254536889785921314925590533812018174275706618240504534607424325562814291668123820111965978619365418761147515284902395689615543541924599498392204214566674597735246723313340030476156665870561056371166340967579029194411257646550121409933810376315239359362657846697690654110617172576918303473981205712941770943422902870366017033838814309345288178005508000998213085113045468818799096893311238207243040603305560742654015225346018090305919311934796931237603768064968673690059243299742870069022426408989147893820411192077392609170347915420483505360454583770249823301815635441820180489436139703582201543251145138128083905498734038963281673497293192924937839055256139261999568876439314002781371822711570921378176857055052291281382553474124310974136484747865774374771014228348322904845740445250456243138639068172628258299293384304792894319401007420283450756702154261293247675442897364414631199722799357629454057560477500195389381320693253430806510190326708379661015665972776309565897672196679754050870051406535147218694366879648937447572543555240890502867289931193605501475533920986625835502171767107690469362366913441034189680750314200074092814978448345011934814339239798774792211791547390151267644156395506206231128707123885339532128689556904814235351103913845036450827767569207952609351312575315705341965337236248071792936013131038472169357685023708089567635086665254765081031652943551734870171716230916890043836502042372106401642299567744237536535863467067093670691955352933007046226779303811016459057673655332566353783567183570339342944900105323366102398626329726377612635258171840178380179480831657462365347098156149641615563208151171452068778013881938592156738936407344684282029205602335148783369708868438217025422271469232963881982262086030993644144278374789035731078015668585438632622640225009225963817162738153671050163440990111396026489972286018617965022099887471568024624116552976485508302127317065151994785500833910232848003498982536645859580958144507067265199441775483927896779105061429282470151793857512111142016876320621900268899952514872601450005547631476350505453275302065481941453298078294597829098592669678556942818711451369187045496269192574262932412763997460595401879803822463487700165979122382879433325973690466107395789494363792528372277694479958685575041685736728409459511851606441801242550338008)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [91546830959,3109815400527848093798171068529,1029096297899700883174177684540994311964874,9634951022064670410703099708094315104968821008,25152079655011275426918013111945494,9858105519232720869098097364751721859027749156,9817547933023637238877780154403119,483588923893469157390240050,9634951022063128898042322425711123196984347024,78431835410090621938130685643658676628,1328608593064803512321091375663553155713433,3774703554052174102115273943467870844939978788592917229845988755786142,11419157683129864489005597643837107164446378494,89161413381217242095078445462601648015964093467135]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 95309971090081316770710727104072258341215983279718024576563785835461094581739313558579717983555100452904494229312221519138603407821139005580507144143409149060405229699683351971527550945346310384253477179429238776034373230819488509453606886904442438217554865669676490539332406973953160064874466493633909125663586111988877764286770536837442283710021714554136824155579643922344439076550168828850249928030821924566619215025450452170039004457687531917423149415744506613418157401215726051774591032349653097047089859725978094959269514261561730954845601400141768558732298893557653114219843959644158992129952718411169825757987062104834844593449832640795005317781354294739540764018075998508543409514904408139404687994168069819897298539677608757926440684721010176747101667185364001739469951773880136416619261680668936025363025495247298444278081207189541262352460414975779588424274657701640871019566504921697301240952774037145609826931003806564200594211724913773749071140474221854896687072125536398427285254494931750927945901947191623644927834326396699153280107145085409642358609637063695534684856176070643713678787180365835852756869893795365481114982421803221438202444559872849461963618123351522384899445695013399469765530536923164458044211127249821404856882165045052519356146226955338933375380017942130337173321748739067347660401855320821763284096725911379233408975719988546471762591410709885266588218689366486402052068495001205636445935941537521182570509025100970870717934462572423780986695446284005695524960203702055128543732561294675299892406406796539782244733795107725021396899210279987505417183659635301427681858146896747864948545255116823257981466151480022364826939423510890491744099985616962534720718532913464827219753941650872973290026700123522942560463763598195752960487240273372216280200984585383022490769707317190563348711807091579610714533363588467673804532968468492589543249598393995292513196071347392461981107545477355006581115242342325779895243511571880973709556827641340285220715587261946933406891180402459566955662165688921608061408247199939301918970790473223239844340344716494879526405107615249666896643983722733281279426085767467704970178417727297712030403003535641958980232977024525499562556543274289464837651902902457947850374988312463249242168555109121905266053225526626284662633871778644668283408720567269315538389998593678020365863244545812383429566538818708182522590804725766985536726815800791700105718255939391074935171736900299821714322145104915872805967234788621592148678063931717876025571391010599361198844863722534652745201471532101800138377146256340301813516058976522009609703367733201728427957006361510091822278613759047479010758340797451251168556579700764432535698328808571320245624682078854928883725694123178725210332379359931085917077330424002000098900430361470051219257508809729)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [77102282875959514267145130207605475963,20609305285083760240568042748398232,6130718568842493719295465239573599895625446543006050306718,125622106677209580465597861882445613835,9411899765131776734010606269287181,261157199273657172350487313,297427631166020182354905874,17526062069169126805863081129036564,421287133626354734064265880724632633738817413524507809390095256371,26043822270588930328339823767505717,116931014403528423534386223287031719212474667125571,25962752060549764298613802255960907,1029094305274661704883481520984028817050446,28189525564073735637839,37966952128980427947018234609514874759019455941900814407977826,80427705743791370236708110361745607527,23041728526713207425733950033251191,28071815644159003523500868197337977,290168319765250312208403323,1198469832893439347130444303236,222465965307826231103474565,222465965307936169381317510,2535562346143667053300809354123,35421514020055386868620,1556460615447779163958407269200873146359108492638797773224197742114787201771376075621954145173,696962762476705602483554040788497892035508,146895028264034061836790922810009340871,14929616460539101757840987073039329,9857958474048435020503238197081652588832377826,62683794713516827724448736293378864387706824179288774473247669518924133312685673963964821689973451132827998112767]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 18300114871856933851975770451166090469054851833748841763948582822932965437062405364007186308880202627421703809601214564724703315446573942278085918330684798698956639147222387171825499579821324202133816675896065345870036426995994589467506353758980702628148688430014396261656948024534065470201461843552580264403256659682637368712574049796775016676814324266792237583874837541767177580865192925705868966323233653720955740713097905015440136811883759383932440716343673838257338737574480175958062968585318144614311195868326459321168929620446376336432973796357811858160241205007513736545290824585553217795754075926899502341833021260786131312523412655642841898607394385309035416373882202471900279438579843594519855872894976823801887029912648167513160562386022511384231502617734406824705383265784596299180190399213079812974276978393504436862815580309631859571084801114545767684877412108002860086527075967968914984309943296407215555345365174320891414788617101565866902355834313021891872911028470002774272781154106803976256625443605020576528465690956230404807733124221956986171937323299288625609936780418646197824334870580862742301022319290610040585229470459641001202458081968518418612527274860064140307341315624609253612384702385378064154262381176452139737022020325724601375812119606904869673444752158014570111420307191224791452849924666240054165278016296881513855914631543693640571628180555008579296015619029035131993127270201973107460998846848927848687184521844430548148306250204661547811823447707451821073360076309326379726168272196127954207174404067051595166302417100505501932102396684901144106077622448748936664456966446981121067877869870023497279418083219557505379988678473284983302369057613294794312840245536122194924515940439617060071430944705374819729268201238090245755189932675292309992745420136452796052575271671617044595893866660453585407393740319639012080174509243510018667866399287047762364888913019562097362116151136154145011632192735967064921757235432446402841746671428552654587404174632196119649636622904911795735552197435659045604420231005331904535641720567066503782910886196189014386953585248500622781152732300442045299745867203137732690634980455434947526656725930289253738247294243565117110656300346637239748555173352545154570354012886117995519428664913990545726627718577674462481903418599888671407164954673249331383653883725433795638280659602472629792884250585804092863682660360959419894338414671107189717072876294953412759196608462367318050967824496803294594512696945387628229789555823690838287475600838279684621711987601479459271920214790026104376845394570606450129858481174988501130356501529875330990489835524465090536861536154343118325153490021926970621158440375168319877420256441380364327556856340466880232551666210921400298688179859161494364893724993066152336056185553986659710888166351289731862122828013466611884963613158106602428364838699256826042784)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [302263924956694936336321553,51026315373445385936825338588588605165443026038380236920343655,5762814863615140214490718336156499825161717287219052039275,12668184548465195399599619214899110895543798957,8631865033630675902502948281009372274951724338316032232622,51227280879324157526564862732427981358446808386496321863732448,3169281252668854065075506695564,28073340824973914783389812637224340,2476148492572767922982004542869,1822462939316628268801447447960,1029096297899591944450720571076803189034393,2139382853850444910465632718237,10223443762676832205735637024918944,1247978974936118802029176049059,25151049593384300097446884882042276,631628548027845799785976246170498867285450,3377240678505453286158719143371,3525797111177821447951515536844,2436488452504506369533488647631,1366656407507755660036040717939337499135470,10385792160307066378863977521892849,37966952069115859068020450854019993840116386748162272031034879]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 3185666667249192812291760153313495782543435097312860130240920231585399306734874812849564052638329230066992961824611677558981174636741445230733377259280518956810199779242856212099281185493169430401647664941018359211005451687826957846007985846220443840297760358009293969432223462886403517695375096866221015341394894884039247010618496632789319369578062271350017590260934515362101938278991644584599694238519834219606342792054267850738987304271501992529770452792261715520348730088793598442703333239065332462948809551990136266664195755235766747952723948905483091576820283027311777992949129721151860916380355900470138550724402797781786010512943465560569331903897099070114718307430574432565092758262968603289787142294351492122204800875075314736554931404138367647233821346888794965719926513753271786882330124950002844004896456396855279565680883217556270291492457341408295608429303984087481639188615114494835398100601450119386720376314258216028210411296239111600992570384362606359682634667804584725343129047502597792357839788727218681634386087054836299222956882849105922123082330749288391779252558183782025589901771029574621275687597868490355482402989012828521937079739975447338209489269174571681775783296437433304823956547146822545715349640207328585902811800497971841158254453017739294742295595546944840126777305079425880085532584386484805507845976927087825251364561379474919156952269166364514766689316758672627366589657025791420832630854960146794550449486615313650021119982343706782858636820333150901727023808434875084647975385645988308939023047932738341480120794048425784079459963431489496452310308204866331332766718379176921264694763356955931895977766740332637934700517720136246083703342244070164573553616476761906430892841742527521344978858155124488104514077629108179311006486881701772276136590915830733764089652317464076087056831525081887721191634818704800193262645952285163489924934433182888742037745966182471817415609209247314343574481160301666636604911991448788775991833983236484640647139848455481962559999744366529311121576464002219309056273969648788618307914379062964473568865304711364816894389692715752977538723376530968161005256581445164520778634545002700803280115620571708744223658149220294831103348643725547679567676416882848087736272024337084327633353898164502180620837858504427335718873284302597814761956172335767057807918700023573756663878086565966107515771578399235246700993534148171171083479967424207002767090726008936271522930938864516355993926958151233238722673126098718112313823060049114181328854603114120538919115593774265740391591833329617615705567752877375810284702166467659185809833459012902500766676482137592616759554868793051449750366068509818945676536023501587406139690792604132001549378513055194883070659200425983117166548815333372706540369914219209913489362413704186919901875866998450999604157661)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3733767409819642805329666919939,303473145689913213959032328,7847215342622820054804520783701611108261399958786474135052,766339119816412375974337731506017531399909720237985332,696978715159736605054367635849205708017255,25962752021863252501098548272352872,1128510921842445322150570726809426940041349713850158704,222468621566915249094479476,309521022045381309847850619,59179425048991498456701,24339961177120203982164849943760510,3424308173535937825013886414942056286033770153657620109676295746113177,658853795269505912364633201904667322896043,3387150241825286707254519353004,125619510429707631290011635893343506098,2416720111080502885773590810291,3426735308124878359796177096372,9574198631861074344024187029114657,7870476251750259320011713617219365,19797949462913132638095028219301707,50222797404248226855136875650500412415095093357970728032325467,152341183373805277363195801,15334729818991768106364698599804927]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 53602402102659463418625427085074114361739682156816119659677103642431172871023122654383560914889093884175413024752049525784009691531287725661330464855828886202932709122731154536875543102060104917059512732684765497678521094802001140955641743009279259383996193000823403800763623538774987755833281252855152627654061684764668957078822338486900859973449834708243998736427471374356824761457588538482945185249412252747146779116442159085627058976593166527560223861409706414980914311352079706259145619276125817091067054327514285318681781408496533539303392759674753790953141034886186822972898094028240683988104430496563171394876840276338975918657483751733982611901859801460018170404243706289660078508914456503309515730531928750374581837611930311719179280211539402036931867580982379659818334775150359842883739501925546544975768337181701054087833322011824310230261271342693700858456363406698462924729750217320894333486424889430373506272615304126717496624069399836684044223489243833279097371649753855242979547063942692268818053891632013685052666433930442202588054614205670260767719855419706821460026522618690875094372494800755622596726779445375774423655482892320225507725089898657756645542793584731878403350032803656425589809508645589034119584606455211463357912334177090468329194032821285467991077974099548592829054162940473326001082375234222832944092403258895156784358030451596101723674492429476064001918792626104739076414953878595637651364638741855731785243327793252899447229724562551287088647647872301917570013499389192018528721764127247299913055711245530190057774356513592436619136874351079547431897996509613522258534946786441590519258939998116086688680663347572936374830188190734180472167454706800448061066440641603705418829861257106859367356825068981453806706297195891602439200050749425127696971172195261000211973618910891748564565039524183696400558508152961246967104261892375647006479064103007185845251226442518467251096332667083434770637206955443673977579931761390464335506747391926495437726882230522465468894439680528943551423787955349604746024420064896593727779436006592728856228550852114231577581559047587012071721934744244619669008435015011011711813250023455597372249942514602864322924621954158563236858656726155021651087903147384000552291278088798776018493914880046677465969960869320559100393639432277845514540211688246294619196903789035724304651435172865910367146471597247971271313132152343362453157019170184694200114790556771484141129747479053931363733426211677845816668779486607506993614934404538331585547395907787162341007035792612787077907970291600690802850311670697822072767846279012161599653162946187265435516397958222566191075684099186320491279774949096076547731627181605704306973598421376055192049393859116857429834187988383177866598919683899551813412265524326928599505248964208544318606656917861575716220132182144144613157429864992290405)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [297431761831516819572936704,302263924956582800647868417,31879504854181009313796,265995558955293506300825605,261149819278920614754930696,670710146551820,8141466460553591467810332248710162139260417847174586060817,8430231629206514796018355447283248097294340114,17710387678580137283604,11775822545832538887486549776714943233272369173,21252829110860616880153,21252378744308864077854,17710423707376619376671,37782246776188785283104,32762966897912428908577,17858051731752616775714,31878207808685253283875,27155841325824199053348,454574557099129827499986981,10883792737894072706298061188482047314949492777,215213000686023576182870058,302266286319908840495140907,2436495711077352805119146217525,309522644602202283405168694,145085266750359563798859837,297431761831569602573520958,309521315175594685394341951,297417890312371743125819456,295010367804962257611542593,222464489568375107572486210,309521022117447701052674115,294999743182957121370869836,309517478973484664760225869,155969879221946667058745422,222464193483615637577945167,411049685205625083615924304,413470488504063318486110289,454574999820961199659208786,418302649899564488285147219,215201488548504149936590932,261154395440589170500325461,2545458626037546579953897394262,3367319021352054646369669501015,3763492480381408751883483238488,3525804362961725524681010860121,1267801731895307613629821112411,3723878398533602470356085133404,3486193907448908468233561755741,3367343200311222857509907353694,3763492480380958365525486784607,252568653849713965511148687231720804448,2377130215865602325240862888033,1822441187359044703627729686626,2139411873677871924543833165923,3763488852275243858746142019684,3367452008062711170393726144613,1137471021622419094467005526152559689972853379984969830,10385811996361914633713874610311271,10385831804612797184986214895865960,22718131052432099414376613625417833,9817835173802657499598157733875818,10385831800984691560569015720628331,10385554468561983666976570370609260,27586226269962689948637972740591725,27666444769999501867644804946350190,166171512392256818178519709904724709490,85080734143412217483360249268320096371,80427056776024415013560139935677829236,80426488680359608442948388904378355829,81092481971254935984397990439313690742,39575483989559487252291220400929722087333598611261924714107001,2047276970872992794462080428949388935319676,261151590544702450162389135,2179035624275579635935971922069,862025169784982,870821262807191,4100156549409553922287173488792,4139770630666686091083945463961,60212442717119233347738,4139818997736120915357194604699,4238854200878951337349124542620,4090301394688804048875732422816,114094952609,4110074578604667877296456814755,112484798628,4149671732834290074239228989606,4149722516574502302070890385576,4149729772933595349013267173546,115170201771,116241911980,116242895021,116243091630,4288323435380931724071840370864,855428100018353,881816379084981,60358935634250901377207,18301332060061741895868,22728622695355737919677,15334660494349568125069304248848574,21843178979816605634752,379616137759744881664643265,374779844185476006260035779,413466946621105970512449732,1267801729386442289227089203398,3367319022680220230683684950218,901325534739433201659852673228,2436545268771329246943075651790,10385554468565378372295882089353424,33588938105377438162141992201113810,10385455401926031656809066318844118,1242249362158348048608959474577486062730125435912999128,730408836649658123452427284715768712647808519628574937,196733938192682995850503834172878246120,196733938192682995850503834172878803177,265994673007174803532828908,11463949762224726681710750970514443160393502970,6130640704414899490249023323036519203580183230023276843265,170150920017450605995208310235067076866,1393918875892200729093368866075789525405972,5709540715650879627715404830910261501646131480,1938332112757547318535844193863760106115353,2931564125309631142424319152410,3377206820907235230660681814299,760341851683875930844527005411217506524433707769385249,3525804362961725544479736353059,10223443756631760836153692158841124,295010370146974805091045669,85080734083962077393206283680437260582,85080734143396499381615892834337837351,4522141853204435241,51427314286650517745238009039263448572476097915855518900703534,8430362329540292156420642667477119747301855536,22717170354138705659981423488684337,27666078297429713243424552802472242,2971255582984216922732542447923,3367348036162057254217773273396,170160981271239324965703342777271341366,294999741903844669391655223,1238086332297592839738391056697,25962752021863400093065534578938170,151129453342743318535885116,6866148777041250890276196172868611179558863202508212064587,135413860355620489591804237,26611551490636024528155423554163022,5709649635920062250837370382568409782698299727,85080734133505067882644987583461118297,3367343201787034445413790044506,10142205167402815423368313552949595,83084944691746154142610663478081278307,27666444765163355705146149899784551,1709662362672979074566373262137031475614059,63075408113381633817987511030235684632210406739762138845434228,125622187806837116658616626646967308661,588077057359960821147004022055714559381885,2535562352047579988188252262787,93547434874566502798327354098093725044816496349577,69061706636790879502562969453048450544634573017559,6277475922194024062540443267692035471305234054603145499123,33507352825232333327179738734252532,626962548678914909837501561643626736580059081107268866815363437055]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 438786067998582598921768728839781955715622872354233421053286221968479551622873310805044027006214578585051199234143164156122811200003259873173282126784219662195664817184498138498698716574854851028369473335222129458287277127676074621683542708697312479054405038493070617187001954358810472741231631680221116800179190729261544889055301480571738435918297230084106004966150676463490991409903984835657168649764782818983945791928763297788200974649077294276887123625433771817492648899093854201561369441059848933165019316253884938788680989253243478391270538869051724734357487344988569148667686145056548483581511496642270699713776261853898409374469690308186878286310490569397881820917007748532005712944229985139481756286167901016729774163164862110794268517234823558269784260765612796145564788515889365049150929258701201885726528468128099872430881059802922250907120234564133332658539374051468010987858889085170942458576043175297539109740714451901284436113842019666122868292155863627012040347078455167201836003261768898817921561181998165414366745358612283842200489283332932416639498259475754903143659667269464503843403164185721054870435019248857485666569114224428106716584695460103495955427300273229212969613620023710733076395265555093839863739934875820875576096264766829025757935719020349224959774861722014165764836755624653747978405642296011374640552119100562342240008813604313443364164193573209320799776544204607558018205995856166070912314184627972454856701810559373623149553989603813219020281081500346076325513246909202520062823225211387467284583981284112105031785960954166034969391352089351638862566071152763070365541123879561762695362766878824522202503827366999352287709296815205311727233270907410441237948039542596086941664128987817508335142087400695935901641273713821023555586804903722688247467978874580278992540386921788907345669345517778655392268450638175446051041270826871718196690911814351538216868753575864885841576589959231312798730414013095250713395156921412322808072137175981169337060545943348957980126035998481610206962831130701411147685214008972337896813530956447143409834378030641210190588052803097943034712413328271589838326198317027744404952127775673610277229729974407998226513326510321062969580420674164275387919939306965837241657670685417113731012865499661408287814181605975614172410890900330749155492245140294607249710251020225599471138845368949481134645845593511463457061010578623410089196765936185297215087736571590139965597257894293552685446510126772435276176533918064594904382224997029349326935364186402895264968783663163035099757933630967777190839737461101710383007201772596473611235170062789592578002447335998383498020817172563496561310016912265023589481207276231543964999906017783719143570407473809858798107766850477632658074716241292481530874250672293671872682192949739572980989378198627231778993975129622350004685926734806254495262786272159924436661554957597772277241472381522083151861151220015593115391392778487441753686750006596083206344252619933855625249108950323337163251790603188870475656792211270819300442765505150935943206180011891819533591796071053686979641646387717808021151195473999532308167404782348505328351802013966183261672851207954251688913646930904206740478338739227871286490743852477907636855309485261290312537374344357485396923912232139533329507943952413958397652283176357011049683834267760451041628989635809643101905566993443167496953781964864603554129329791062035422)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [10127796143390429283240377234286491058244716155672134898190,152338822082457663496016400,22717170354137377278219939782120110,28883300214535773545715035251266223,143608414684428921541145484081658878374664015598257,8729471780735156339643094868720084459423443414892924785332,24339961226686310358482218873115420,8430384110934845145369344735030062556344406988,8430362316912220518548009714617586211112113128,126431310786761700879529930775483223079578581783530,17242135100390063409376939380356894130900442184098690427674705634474083344920690840564,1725642299276004947443496536117097275537363148524042895149902346900479]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 15071032091845611120676544307720705561538229355885422837470313914481055350594751473910119744533187950428278673615428694607367248226456113230401668612891539962711321025515592677381249012502727555245286204405442002938592894687129472838105663109724981848586830636435936715201610109928333861812749067019053188741113585938670076323500289263768986708157898642856557969576311368007407265478768441400836920340342278451512210436597512418560131496754902533090537463714202760317770712844207429771153878143867610652420779097709200001884276348491696602634580635713475132975464061996639611805349395707959324993277000979897396515405527552468945355284711072913623769887309861206871547891383793601259355901165123780419896479809939033674213596151158742581273620414505416749317002463056907465032733843112431669064599509078072231284873428990399870125512907542083392664276705726504644473224142017789738924067748222876960585368116027407341310495875944016204854966805587101066804036416074819434323801807140902482784504469111317563799917216470380825893132129827200311600064387676906050169967742256925146348506000873242512164911526511053614639176229341634216348570605641873305764834878977514560444438417434905462488186565988218778595942329427025523938265473456652800020120631641031611019495444093658636317443308653269886139239624041836949551102978283920071556139637273473636700810726359810868161825926297152428259404039939394202847769153079315382380518991103494688232408696056158592288455714021408023723157620794238402057671685065571124644942499013453141430958645764370536626191897812632815645177470851860450849735452986372788889693297075461363900155989536496539622160690627240721615994291880718869278887737477113903331875693345707043372047692266910120409456513977145999796705619320365849935113745439385929762571866691606068867964825022118961809970705251790656376581262652348320094482834661673126822679224002204336770803724106981804344682305765583111351096357285445163963950543839854819988773817695925059700784704545304172043170941187539395604688263344818392495949089083905391081101786825840358591840114343719512968763704555296477647166919974405936464846844243990578715422632523689769543930904110838090713335053370560271892578766879602594338690328470991052295293142654026918395383575767186971485927936454246947339162874173358028978672203501215546384711307370318519277006808071438300584462780863273615378247537281468240446205327766299911173704788133030553249247826769782391798495310778921550827635988972120900354356919581557308708522080570858781391272277173941555172669771701839578169658982265657033653300425891683525366157100369487936521303071853502267544292845948265967055517592246462803780035744387258618690497923217915550844990467691800988913736640677558464152776874346674699318353398287809724801)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1203364071620245256011228580813981403239472,1203364071620245256012409172434698814542903,226643515635060454445679444920107979836,3525793483219698919147957245096,36962566808474307568106131077130919401572574925475492173501892,33670067738959441122821997867619782,4209126711137056274081923880402,3367337157157936372267916514771,631625224633317973170460694487459376158164,85080409565413254817331911637504153048,125622187806837114887476978598554818009,163514516902550386756742648168316196320,69061528203594073345288973263103512997583571932658,309517478252853749068027386,29221804551707462161916,89893234635662857416301599087428448695059694540287]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1002228533292405492274709198114329335906356403479512503406471116084306617267805654980131859625874677621977012039419509703482901828436279675295151567820659418751140565865055807146165312382245072286160422704378831419848151537556687684615508157991778792011157269616031078312112247994023470422643389058469968855441326748719426689522784979118022029618682336444939959996415288655035263797784954273597757455442618244178368535205418441789933956000966165243838607267071961509880368173065463663180238273808625762514973286998657419541923684555124392679878408228607810110833475433078111144342305087526326267302914812818748174099343015200505053271150278368935814505191319678076025354144386631029918443265130356036746516216389187003217473243283585027460276188112239733639896811802890432630238128983659999461544584418039188314855857601876236083109603192367014418938176581149997359469520313586821482419546382921853330411807702161800373658806264059375149299850514637646991367184039992309339790135832888233383111828789503198463770962513790557441992940756254598889979094677565011258268625616407000289701966818663342526181886214617691666801637879279180972362684653781381328024722274135451665365428588069212143357266893939918185711457956032122760563252526856050371819733748450316444868904900005613103815992942184521991624417982465279037479034471780055515348882500774041726430484861029090709552754564859168067112994521777489257197784753269440338806231122689613952319505798620602008246485707682484711717834303718699711829472602738373504237269285303449592285918004696824260943584937651705946474003871524549958357770690318792468251933859457770523263298581046740684480960830960803124661590085479907698712284495324040727806977566037261910484759564648373033408845898477035070773205134969411751569029117107752114618794591607310779071276146483403453640379846783169237283912269307383756305477836090627999587146640993915655661548995487973385669355130318049005005163402015629640779729658492707439368547116345329755230801370521516065398259801323058946442911629604908320802690743205257267473366295919255986548640960561696853973290088697940973817561129139234814623243797431741131224425595112178095877487786455464651693270519175020086509748042287827156386781946151911238444440484180160398017444328504568670912837040607022113368517389370020898187662679495251744579529102291409667551126589065976526039165652982618271659558458184999387876912348440217970931275254844986378546143885743949058534712654854909160037634446707692430130967661834230885994210321470938878843459578077335713821084419219066904364497950308297525168523058425654785733559766999525239415662009864936320798805197370218548165998993135447181113455426163306269644992652677023865147713492239688854820865499832472245328407358471285173260037269242820192703692717111813816936548830685477840361076)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [401546504463344005001389373135017402817387864567026057594142643713,3367337155829698736965522937430,33994556557875308996642865295578766,649583773184254145370322113910520162701702447340770964,28383351372882696268467034913882784356153609332155545736537662186759050944,30911660032862518527024222683059937,30506011840789485118536478342534882,83086567423178239557164177051620398822,83086567423172194928066092906872198906,21252198551937204508412,79098477856964525947216376119673116435,152338674418424285179172689,153098006029362289773001891876872226947936019306329,125622187806840741664935822486078936948,696981374021505145368362056057122565576567,17710603882151261394855,1551831159925417528819636474137206391232447,1029096964055211452127498336079054201870315,2535567196015630295672784574446,6277766294803328368798456270502746441111137095465878968303,8430493001293882487946620577887341972382734333,2535562352047057548638830352382,170158709047081168875052672312219949055]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1091896515217103173087445837835110351856558680652488728645944057015206689916496398111376128150824579948662004846151817633462048180848338756033127122865915975493406113673888426546970023296066785525728258795181529176539883790190808908279547208758097506291117731189949924730124869462417998427470270260623432603039078476386652016823476742118838867023282483869651920161106775229363264124880660670368840691502999886957414183214514002538090420559413214468005680469124264341979873846701837607617185146209200258277485863208996691683613868602692964690582658342717135372850453967389562600915539019401869106729818178535524372146868451270471677392172600479098000415085729006552084006513218048516817477697599062144010356415027591578662772294028798494025532776254703721073628736193398118494476097640253374932702392953934125514123072454020634635526123028468750096065279709360214369628730496763337602728599719253869123561595190431741339043432152708240199715733035867239384964645829404252383886892520845973876349273204100011432318573942755106146200759035289434144927564485756139732597111088930324960300097963564462063583406810431524445038399047231162781480618279891750912390155194827473658709701124301986208323493725584714406879547230249993724147591735211059986615968673815174846213278258488695802352964419736389326341489697003549113894421062658326869526381858692751800018355442201674518249556893125117825346156847677835318721300146757298789648811318670346698842767400697205409488050304797743586870878091249193073173454100981382391176930626017691600153256488041398986724500647611538041113542500889987422246057164205857851022972891722494403756170476788812432091235204587503252061501811774653135539488720132051027197770013187537786523695155051804420327875367797573146806512904188406772030948786191388001853347886478524091411172479988528612565548400281883610833050819392526927154146725227762437591555750111493667336620404548758165042903485336841059315021490480617825490568337671611134758057604978164311647008950023521603963857254732808061404899959769021409866175965397466636867616642259044346247356096316586781886261564093758164311314530934332593368539932133022106050856437949853726473039803497978183992294568770813304477309489799174493610694242391062259755716244006717422509747099095831071480874308126128493715444204161260911356900613806381574905976297685272847692519787966504225234116421641170659950839938067933816595496919381762831524673549750761142223606465126968679902271371243090022534212673382705254583164166647829433363490307455726533499702670530055736312276831124591350501432454308364680365691920105542749552986237950996933724474017016159204689883490828769989302031032634652758799504778069962579809272883438230129723022202658726109080489204552738523143802288138326638900974106641133089884025622196147115918081198059665601713138596558833168058600507488912688)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [16949437556829239891407908331233542660706686979,365207340926676709964329107287148805263790220012836918,3089876217726558615160391935852239370737136809954285082688,2139382853850444941251958298717,178938879480799859062921312,20770653271215395600345839761643677,3367319022680328323671811610812,15334739722512229963359487469214059,297427630301329053899774317,11330118074434234494714101198767328281712974192,1399387324735341351995268383305192583911796,4634568859714377426562885533867860790089185096150176029071,730408835712803568642311297758044531076402248638454164,2476164208903751092053599476117,565753134322620549413280933604403195122308996831959493,37967050148830474797221279029765099290306319808328851463657928,89161234828223093822433081707125582421086312520137,8430487553451319131085332279478574482258188776,229713616150447337394428394,8430487553451319131102259159540679143521704446,2307734233317814012724451760639]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 23119008749390191117286203502828426460825427486752065345493797424226519320076405747078867868675734555036640152253523347464001999239226352997160121226623684185069689452163958787504180306391865659769049538708084903706005279247253071144140834344808893269262925276678745041917380965676506368487874935857108087158757010188424623197309181376955279714952606061777239946422271261715825729966562036528307462246295321648401305172528481826933913282082438748074535577469517214565934175483558889681846009517931143295080406466229053945636496104608581306305714439864734524548625072432486144434037332254305838947385488048699271596226984801601326220623512921920660597557226072232499405856174253603772862374503899403877562972998629176129028700390142908872494517501953360462243672529546542731035918929155367785205095540467722391229147518338611323974574894472166917810940106980184720747605671725542313445970741318473760361676761822840009315456003061297403673371466031169083086574232836039172398042383556381936944493758323383691580733044191420122796127030069131884692128172739126202171328696097786896874974134846956384815671516004294493236493415579692790035199088247429076545722438496620855790849006283534741131489019157044084781626816805706130054562059081783306976776764025796743722428556786319702069395231004264834826195387123494340742531132858022821885139046506957021523369629157980064790919788834359260437456876582561595319804535687185035258183886233717535508036220090150688151630695970004664631217351037395324366217526278432995465530001336582620155875546559804114687323393170132746357489338829387397618706909833166386359872202476630656433815594454494519764952976052324620249661752366657254046813744061145285287905030369074893239863835911429903191849702870858400886755244484347692951402914153911492140996853330159334195848560352846395857854758282308586987433073624013206193061050768363490523095745895936732984156391336703294873401338012703643541010457374007657279386096770463118581984791098369763972229385073851482477273271007337681630521224125356352390638716829457261729467245687040376706284517538542555631703894363657935105719253398311237123415784403956755648032023050469850545512947254178765812191721620508569878496412564222903030448455066709669166871291167816499322404695211747391465138394314533305995231552399230211453901831819594684825011468928444100200900044695633362753965794183052274222432885787653726570684354647727444275035649580506014124244780718233294519700781753681274189810869715516686957186080020873826624709452085957107670345101457427813614040714641042603978108333607683177990535162880331785580810089216523244468175813850028677491607562739168721888788745931738553977332933541957656430630484667499597517239257311757844328485712780686522526592778972754146617942308837804014493928486631919772280259483564)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [488424627460173446358620762,261149819711310169112861321,125624053976704461626434435749109488327,295009778626070998531332808,2436527156283789456055804385994,20852733814431123336610202263771874,631625224552188303323635254974906223975252,3316474981138565274725697711421501859793011262728924221139352340585303,78926664255587637415569772947855660055789400906597,696981371587457503959413003899279397280620,1020755866017575049549354630809667938535229547159903085,1029093639443600374618974763462682628381619,20284588622345375673949257483606967,69060457642591327846844234989646552170774401801163,8430335094322947953301098434940867566506007551]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 40723719593026698870452164294706492620560894915217126620666650096969213404563555174914831778490147462200332124825080736730894593912904477013690002091784467535382395548503834229522912729789634859427221870498507931421059366160987159076873215798878417707985045715127837934266898627594596966798514383959007491740885151339192535559783320726671048295905769458691516123626789407187283860739080009325157737165819283818297682076219012695343032505629646254303268267543353165419940015060879700053373660191405307632229414007523371915993429649002916921033673524583154783040838436340103617347894855704141417721029260896587057602027165003093433472566168741196797809284518883630668831001776227462316204310335575323711313616168032734001712728705613915662043557312374582557383050751425256527091427320005929414416227496522690651607834981443342185259341216723162400599324619994141927982362009881979825303534442663929448913340792859272048013774248945831748471709406029160007695659592618818538657046260514594814928235427477557926665963618572591707637633113562033087630315486257269808403695947521117198847415859326117639189449014868863014681053062889617791307824419838035512579807495795837772217375668789019050566924524993972891484701346226754166556289472338133537245073505773258492571364615136806487844999658662829092194319094242108292134096163752024020094042128244558709921798741882402122456103482660787638014115093481794323470591787620286598277840804955048862908610591292137006705441613727960964699568877806094894823017261916316379228930947447108662089786133719192274448223874531699308172594532634075670485795551283221287170390732538014972090095516764168555474520928159409819018214126767075106365830359251606522736132055292460063602394276571324693397204778562973403144748402201433119866876454481674839269682714284558663170729385605561729032720921041025467395635494436825210839706945419847632279408870614442029978537994387239547507357068832053596450509711843884913064752156640556038609500742885220051482129122537664509153606324197613934953772037162980817779533938860351840407093632368253606700175511148950089934394027248064153935746492803134108576651351323554093286283118373893059701511728172247763504289530082428855697403655207560949888223888037496282655982820648139493621134472441459266378905815888109968790895637703039108050526308074752191590706381136363985371916228980601207719224983661717437269327173107832297156834313454245266816098947390184425887696774071667778493917737094798766734967342694886260496652523347626906517547730672008840469996741865694365376260652448595228152693311991900153230138349512216692063892123349818491853300667052914067846490114450837313689382964198324740380458678787329958310262963647211687698846670608364206013911024153859869164915784627143360953162209317053413316370807040748923205970125224204223425)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [37487225061953314348187,1254204080399312972349770241111274647318812024057552120,15334690204910510974195901827833182,27610274885747909371822985292696468007192426042347056041002560888259632498,1029081010885204491837194395599731715497336,89160030364725901338968425554324739234477250633081,565753134322620548082998173291934921146177678927125933,41525516484209438307004177444798058060034307792093917013564337931692989899,618778414788875093027834958492488794594447030710945319379308305879,137389584287755339494684291483724885008771869105626,9220558806216607627963687818279474192127631024119029358046,8484278483796145372134104422858002454037731193440931864033,3464664172201565076814654341185528184774639455597189528376507431312895]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 2613074131893118578269096344022029195562586037496583855617734927132008585820880803614434711434189470784867356294506710731129133395411149133676456637609090305254386111250874854360511570096692208810250072484626719815205715599364701347118695838158155322870321351186582041452113716910543248633176174516350141855328643446720669283773488566813475898527008731010465723789984880771190090892889142349735984689742108213893050244589742164593245617201954976484151306294431023104551243733926904342346834229997034229285432851820182361608229215390165171630151369640128522141252914195296116533071537504978688949648491860151742813385890399295808410346894349233456405437454749681258122223718733223174346451984827073874836198281471137469784611345840667115721980689937945127695618374841964275195098432523093044882716117484015567469368909357232578774549973196968690504293966550584515115199769932922430780841441564489450676803491435446685268139099833050741979303554806206367903848278457946274435544770426967189431358802651392265439179274648650017576192345788098732176752264823745137435301466189761709558624823891613085878540141057251962853343614624634365808560701926540996774915064898085547237718924573640323249828540565688640203763659664592411580362678145882285286600260266281694488838484715879641090989110178119990959760900597567430971982846246570299666914017036028179200622396729121778118055839635553732389474206682698459993561391384191650593201962709529192053709187664869921583545402543450627059346133251249605693132160909196169192667564675047000844343473248876677682753757151820632829390172666298438213308825092982675789335129346016278872612963860391899997317216464772066486420167787937577003572721467823224183086346880191678367857718338909967139996393646743997899925208757582230216840499154938055248251791882100277229915784277597917519869069154360677129416986863684582844235021884269886632217180697793606279605641646046251649290097257721784206228158278570912519229962782692414097399518739094221981388809827644552391556540971322931880135721130187868805753769893650126897600890475376379236874664557205857583521207278808927291814116297256035240351535259870486280526802656387332970666457607071143429045114740115715033632441372670716991491439125175993617039739992454033016560509181053793616133794978689580631095003162730543596108703776774615248359583502410420932437647426822327797220077683272951405942318575717191940033912878531529471742683097490274639611516663463163341067610906628019934460815469441058916047826097925811823304529901082517378050945914452324625193762429910123380576714256548157682572346075410402747688718797452457334710212657402106177565883999464331831770694281467136390069449151005270384541212358430511700021734347817373742607088524482872067893364096799043913144746183259990526520193336177421662)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [137389584287755340224851037215627868238227604037152,565760808410478562092364968266183431847210097511947853,1035720912256141180963815719884575774146796520628739662,170821131960394878504457142846486404754,2179025949326311121231114690196,11764748413255312802042188019818135,4634649676370684538786129972590871033263644483674174021282,20852496040465359324375874851790499,565753134322571547422161518537905421901055126666010381,2139353837858517594419646717773,23854983352774676841721425484658066090226229386735122672490687884618915735,103978246964484831548563374,170821131960380371394621767296389930976,12008384938271934897371096319549410,2139339323074836684206376771555,1047157851820025613816492444878053669328769794070527861834920148300962033088008681102538235903]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 17299827348126777350795285636448127476142540219610241179118310268838029329226298429880508061087864231461836335082608486477537970829373535723970927269768285642849355826139649804260209914093281623441817479539489037930499089574425848366663190025500626356056202725289473925100362938905762752854608581866752706010556309263878423411017682453808053063335604161432408916551001001028941843873051406895573638451484520266866785105459009498495297348449284592154753037427701336774377735906904002599084258816367249908181183896548530128470432209139700543255046234496661133708728159286174794840590080554106578538526503516287213446296515226067104784534275386005045013638947583861316452113714911841132619737845784009990976889503100380910460364046896520455402402018977648796421346095317069277693346094677412133064821813076578333376137195068374862157182060541203895324718347710505581253897885992868986351640366896999003897370584338965018655146251663192218418478068078459973823707891200134862028567814910846136911693407433765951478655942221509870719484176612004913635317068491309715358863197634474142778104282577593203589472009957160984854901111344405565192987015360479804816824345018075231593108268904709681006521002906380640775359573307133775553482197462664338714950167442706192469927023846458457234628625382795377885357537429306507735540252567171675199413694244117201268992777858908133230324749573954662179746078186250056693776029007637926372361611183587965318089706383485163683861521583395159808270916146928476031938058821929704084970555121112947165390216859397062475292711834271294037539314537994796386304311923330849643505541615834003690179697884549768447115891594011244112075493289388291386551140452225379277176918446488628398130249270785991937302422766328240168632837258323670614692016641279144738217124175750305380993766214300803963382829796746789288418792302212993352852794338945272408046899096594665523917584403701713630280019866933871601442397233461876662599790378237645500073534980327698399682549147290224872042241738562271187913398259261668297770792506957607853288676491020724834168077948986096948766678585470009311477294049641723337681095201854528483262191055597512129128778974414142529351831392997297986304017041163225256713797741285910971421755864346842962666619328537022420687030773113229246379548025636242666160571751079966607056853339888641296904808777976297699781932319044723964245740469508674416680332030199354604923592081675297746330704013441929220209089957090612620458573283099745993913575227011555107337838530910830918005875914135869678270966258199255156077165538741674958946325157907716174128442394982317067323172423052005547772377785927013162935314442756603199366456098894726563590708858552641349335995576140982179011948308226358077367640463432443060767516030241651560333390815381472708)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [9634989176890081067005594724802299168214147098,294992068634841137736343715,170821131960364654325949108989383860428,1546304227160229086241050626797558221824208,170821132425865168979038584725255938325,170821131960390042801178684329787580700,1399366713019307242193546038812080985793016,195420023194566073517306910858538564350954440372154698264028339880537807970815]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 4430681267732061454597266604024676439598774581476072032688232216201350497810292961828153202538463741980848930322637145563084636216033775474514299621593615727140856185918052077518048672611615566075924776101868148420622281024954445561678682385814382267599058194672873358224148090795523352855632398399801501620360584859077100738715230537996312689241943549607367479012291317258177733654790729395393116087893239800806550599028432013449247687785553606543620465196462861723037661662504981794871906943451180409317393893376400368188648533575665932780321836955628817297302955702544948809950254503792414015063550362538673446103281280193737996524274447265137338160175826118912089270205711820577996578794966885406886453828372408684293642724853783090193043819003685102270300972582007756984514103378790464446005629254393263870323456467751187748991970147702810148749061001579067986553621752655863514237938028031822301262795468085684978145527347332313103057507943542826215999370233189646220864352316127093053217802539762455048841019512042860331566620426593312349085182438244015871548158039189846830925014539448810416256397745102702213297037772371015170427609767692908392497493793305057109661127827394718820624980019996476088745514962725202939639198707320343613148519952828256476509833840416836509719986493566583149266367027549363321779956378933548226875687341076343981708628371137212177048503214992472761150133423174732037157510989155543194774783109754686399923332796669787686768423732402540517650551043391286929534999565026138195921238987339511979413633669915818320685305567090771792115923585334050291464177884928666805787880688463819649144322494898176104461560943358619632708237657542568882244843159530805772333742472744867473875438486243614247176516370389385201834593010162471493716251863372541857709900896976994297520802864894702668335365750993000342454844136530754986372427696372321535789400872297801208487306206235013832300068112709833277306544309317369140340656156829783080556614643030347272591312445607726969782521768472686436476250915553008270013972688012524204243033592851064575042014036292086334994179807813247625857764500422133285028983680006804710424347314813931128730342507823454593623994084162570872072601032285174501732402094442953449103812033615649858012006295569903624290706779909818760902854756755963521881251359770844357414465661777860841525643342526761559600542633462301957438493767037179947909539916113981717634431607782547353501461385049663228098422211865471805845980051138953350065083692779190116401825637648199071972769190331419837765357509600302912055391250360662633757870060424220704480373252455592566635239784308920657129246592544063047788833395774384241015853716337221177133156584763175295445124159216971603774685708)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [188757840229505642510423885577773015565,20852188960005450859421298494202433,1029081010479437443013279791283040754262860,565750942070137331133109196268502900391806443184907087,9634951045989232822176852767077723427904086915,565764828432245146943918080633754387823962533267268493,1029081011371992225845296468885441640063974,565752039088444143894940125488448409363948242675360767]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 367449360532374438123111073259094632944046611093892748921385047298495703852024768116259035396091977336436250086285679433197091014637825444026357557411114416964006505628104794190190988473968614984357439092754551147819799092164012221924002855362374511947353912619699743561985410887543950857222927802878424734014196854265004950721275106323889110531860197332619620456650404688518467735646019905490764274619843473478979611541045948385633787204809407873325990590935736032245414287965647166291869365378485376326459679731502437057331682304676212906342670041908102332897200898864770364996143469140590251775152594262916870981950374258198307793490200800101822026385730147861229645762020124905090567072822791150222859768411472918520931654871904325335576154808994360501322920917944400311872901826063025955209123155737094813768167665062585853274834618799896898456054671502507374532385829172560021014643419853020794609882422993461380408089811423809457723378752719946071467773875451278868880333417630936309692528845486044307131051665070767950196759195165045207849609823402331021168266141450101971123329057184173648989384600239095120486898540636249984776639441863288111768571569946536722462470722761131357992394760151625450122150173397746372597226568842671673193669401913632175101437172559100539277551908622383745305800343759733694048626097814064074633769199503702962934583274301598570275962981630805281500291639244265700302333013892859103488791265235417658096009179187587852523907251351948839772809922914413965031882325809889947781030879186843231506967306119537625110446651675411628500631218408891978270065710020620273703174204810513262043724483181174488701599646884477080873523193057603763377661748026779838529376947590319450190334359988493762455878061582548238614644237543191126237259989454287927602091296941371917352485074484601308703954544762481903167240592039319963146112640934320480472276956865864561612214437730927596660512041006034720366792061658010834378157927860143309010587276200485254838867131825882197923890370754170541392335944440508271232407007566751190647648681954387378001859811644040036854716243265877355135442027682586275286525554700764970157855073988134371986306581189658740811602690708002559118358366463772065156814835470972967555271385320639019091314560514389940084738583437511354740777305327682069128090567260885566793353030298723180859252443733967879195221101085080185408467635694285257855349380282564977524651921075473343571979394848319693220100042357728438921998386737327821810982025923926307864337759159054302175607452782315501880028597670610760017425978271445365664222021169991031861548122987704632540914469200177212912527437279482144912419879705904879330868043273896440949004467007911149226116939574553535288825478994508136651195369035218941)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [15334502018681726482560050365654020,15334502002964657809901743359583500,59622146906759185425887,15334502031979910498320971287422432,69060457642593321607747896492587095656776812258815]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 59087380754115700235724180212987558673251330295240770123762240298322733882432980532285012219639121337124136647993617578181859884032323346617430002094808385640743734367135202700734003461608630973241394835336430599898398148223246795171499018675213635328645682138581670751861740810577762083643793290890820616962144697955624810053726351233576026447404305970041012537716890483564931651889141547204923278800562811530757732049099041142109829789250969709369584901337290105450927071665152044751631772282091290085691366486765115531323719546772134961617257638222167524165250975773793384775939904092478997379304231990110700517253114470083823671436709687374590658690720848401567563088525688164803798621889994963480242463949317907187653370890543442403215369879404650765181170475606038975784640283513004048975049457412467014739011434896586430966387579821197525582284724185438485025287469400693094500164200447746498093016771827409241166529239522738878251581708840583395001224304727511289333429158822427597374302902176407774854749246619722454246571005703772572336621966815827419059042059850100902423914067697567204879345267057610149735509735936637098959611032593898463747954068858623935606003173143878167147165273710657730806225004652007520989863605545132963929900936095646300867551820575850983152080441993573728942461847419787821338708735244544095262200556421210780615325115073436025110182994777757355887822296633876587268737918667190960979074056161877424474199149554491894406093251754184621065998717014963598388538861494762037337162735040190083868220712935003697794660234084931126005938537293446591558359028472926052384149983546886312857546797447892541799300012936405639309129651771274871736871802053403096740519098279034442141004131123259369190647300354440197764809753301675798055049133337679404032200678794240724411267388427164968498176999275865715934609130431714426002671670799041407232849940473185112758014364405365435914607843374457586183377881219211623357993997160350373689759527043261924049573267239998570250071177470941755055779400776036262672945103969487763444218256263481966776119365674373668741388186937476393549744416129434390273462272824325668035414018971914488178964338284911963977376401240153075519919073114409942779741427945809038961446772647936733034760693169389254556940962006171139081600647900301752690073582043458518963312619314696622326777826367916377822661122696204230566481630518683394273186178933820389028390816891046676433928262723064315024112252931161399525245528025607222385164993608113212736032245463541287557993994670032409840331172206644112361671287930266227649333172819877777746972992406122932949324753422847768982634210280437714359036843847224505641251724261237026171195255992802216125752185911978901838280290678983623801969658007449)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1871887451533663603524172179036,297427631382335915475822174,14168630855015668147808,10883961581090857837635817949887816563191375461,188757840229505642510423885578578617959,233962058176035343053845280498841052777,193449974245240891696244331,193449974245240887938147949,297427630193229467627578990,411048357058066173695518323,2278078085696523036048694240884,10385554468565230546141713280198261,3525939764424463910002218919542,3525852721765451656701640074871,1938358033514801127458836362089930903021177,5648694664357515544145149411364953089060876385731873329118596210779782,565743268606574947473378437967171793255053938442004123,152341183373805280584820380,20284588632017521109444359403398920,23041778061239888141703923253274392,3496073248508677235740028331857,1029098956355385428159702340998991589468057,8430378663758518309818775683994364043527645154,8430378663758518418757499141107828234650576895]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 74371069996768003460095293748782359153537010786227663006631896935331805871026843038870230305320242917760768833431384042324241165180617489779121335916202920162754846611051959054153587292253930881853580773409367607851335363009410259725660240052134714566536369708664199920404418142333830403858833805295440795387022441339756150623700347642106294588665717797736932645478182694996800409023811723683336188050957674427339702769087934707031755438661206397730498701121618536184841684185984054087508217767882962474735908463184774316832206421606918168128884850458449867466121101733577053205696012094696494433709618725047318056157935298400991262716013967798865850120806447387771285583821016127504902912019262502528217861788058702189729091160361908961491204943575026325245519960071537515008721851928634963849069673587977487799078994171301566471636205518560149537872869770799140647492684781414708492911111128792902583644469721300905053846006028861831836181691647603850817204675274857478298520901304729470346869000745301088803443022849027279923830399533695747959085288906263676785338945343089080748499645313614833946892211997197922190578826198485231243916407085488198780197211086557852562334530640232924305003803036779481092380623316417403490719156914675573112503629496897286021504086682485450055492947542187382620714205727691904747733698761628941229426395516339183558644650513690344468300579213115517320513102644610059279522830129777849618989881821500963812150346912979907066838079895667041458085436918936690740338829091991067767222653835881700057791567599295158949523962568708034142554117795366890794892463991219441092762442559862882248012298191107314323787695616569221409797041987280454096180187606927393780620688899513366044906165783705987127366096853678683855884892804074011948972939179829280028357388322396347466809124910362931343750498157525747306273455901686602333205125301263561593619625643922122780640424165365057303813298587788705957241085650266189962834627854218262411355600195403771069710944334958278892906418313247277096603574360756640059196027781716895144872248761059676615135739618827041828275574020855263670818410650933289652371827761349697809340893240068417417466945657419138065883140644000062290892772409935786949289719294572065046215017669061431343580133862360968493098710973548971858760261489771601318442562929948752586748825053643216771239706954742567438201471664026023298728135534919702467437212787485045346253995908038958198675074346468592699606199113615225795088963860002615004531152255346284353404027410667600066836409979845490705580603861996099870044210184284059764186859981090601456960227316474505385227270870884212900532247249840328947493160043849266425037758045989950986942162184494967125977165813689591225084953131753851469789317942182481795190293399517328626481307188713071269599714114040193045863985114343075719458613881637689640274335617)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2416681417337203448442641999911,1029093639443709304879951139624469528340533,3109815400085126236027799660791,2416724951357637125842395752696,15334769433071106723106634049972475,8430378650465913892863677667457044055292045565,226183592854746165481722390065715065776875139427536579201106518017808417089873,152877366264531835913293927529969543564,15334769433074796125964571488741774,309521021180690181391149477,93544535167843540666960950331517099822933911300581,170988393158755937355460911928049457251907976910918773792915421981340823480831]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 207456406896387758594786147739473954145095175530709107808356575666539417741716624542428173788997015597380619279214400541571935728711379313878293828000225644477349788940801431572573139487310405965949798609888518004270513500966519194286223441849998657912329392228022629342737984986125488062763551216794823043794029255603455262719387439760190301046559802651160843051481181075266477811965605472552695230745190292564170218033083340148823328074165507605573841068083519674859135995758106931340174356148555944675261168037139265025103744728882415980918442260813611089466438625113371370316615284695309560638878075909727385510283608842372386905295506290184791196538228213983849382847906097881059359491466454168252486195219017757698914163777793114463514324722267487850742780195586619613369128405833466916614831482043115837961032386674870950126408286961139092648517799946129648557021876885515674551255782719827145612770110695559757024443514121963514284517688936985610147179231020424075934199474835634307941463233552810080315653258366937259587603177709406322058750701969143528006146156129356600072078605060919996131706609526003526553791382796369869527913339239874784905525008174166932078466842954769910613645335063750338640404360549854701004700386769512646568161686890224505095045293235126096455118995221759581911961502384705461806116109414826290193821863500202172978128278396817645354379901209612095697755743409940139625236236551407898489076589732144708810354874257952961688950925063441410364880287033921598880304853682166588423319450189588091385753944597408808457557096907993221418224168325973087583560288699950647891505121830119721054656171996496245745542936961736903733806238761655398601888765180258287049684417332158064270639307857936359864978928409464009423698102471509148618661556884157150019305813805789689852029507566286958192127122407594650373802354134444241953055630581430027479229784472187321207083547978279366864785706928727408694795381814139650662426454818892300834913433107881059497812040478056809720995211519112018577016622545773134770284070382381815578916197693643494098203832391896176209068932481248035136544270868636633318714146016670241547125118321626165711471090261693845355894202613415684369367085667207649616735812703080749946309611718856149163196021608557829026355029800025612628716788370007238028030508154540478294573117619356476311662321364982860839331645638162379715579839945021386916171781727914841571903462135606338586545536584360003638231812662106098100001289185700961122217049492949405582827495612691659524238565202233812974961110404542815460158551843894371575394693260752554997560263834831319139920528955121219371463282722415164374546444344106031863844648235050437607648140704191017815785742279818886683317132924074008876460292834112112031396273673948032637298)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [208698693768209177803554119303692479225,1871920096810437823612505222060,2545433222656681185537285876653,15334502018681283760702281336417198,69061483602103676770929452148176109872098247994307,68300261831059684457017925816004074362978592018080543145749451,9813356968364846224036087721623911531981597645,8430552875037696273813829872376795707095313360,1871887450353071982806760877010,421298182919231315521336962285856274312909962005891636830000540657,117029796246862226244025059871603969446177444460586789697053041689436612178467666563164008324195085311]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 18262063377224325663988378596061116056774175485381815551859788170154326008954629715171971402908902119616055859122834207964509003255629727607270159088108103887850263418153275657604731325756317251478474187298970314188087961370972371961674315484788610705665768542078467074812249813330358815633909297905540353580990369069792113887588577680212132876915962494198500287560407012393503787467478925547648454539832791092741712049293984964463939489121451362981405635726674293092313086022646453582749563269423279865753953184258821802211002667868923804679656783919184536961229321945662488582339420060299628017941053627646300034219532690644027698326746953518001198863590699481440011899119645880297298645415237346953959606552456898418100984477170816380345530828229746800732450449261981323147187410090676792973841144526540021695189210517921516848585332900449841503246145897864864631022459523966798573568307498408813619661267922312936092288297635548896432655908872819103560500095292334209916189402150178664839215011185163596857663929080173911953808815970623450734547829083633254685083062404842634916415378269697768369480328806906499204504661682212121623638040223644107182165712993741068991202648565980108672484356873044728702211158269682677191545252661451562749799287330322167310834147372302983463667104106135995846127453898536003694912772494345190520543148488335583865450709852929095956556835222209649473754318851355929730676215066778353517855039339622434845545854124016123711605926125443046776094566859652623601531241076178060362362865532502435553298970188038237683615269386094875323816177451212075995522241590042476463488864256340946843152776333419246098797630821632095466921428052846797773292649055993503297252207734997092250536545950196458260984715147552747436612187515071392053638653451737951233837377533681664603812858350520827089337733752161445342448376727776145094072209323513066883677690349180487862931817270297479530961755317810778290274360720307265182643118304275473247030526494783111637446540877826776865092119805152297585950930164225546090772316781100903019127942125949674583525574266581598532647154191611929590325986665001960592248442164799674615310322028041189437568810946296733099380460664074018743030246721303439662256672691009933122797396240504810922552924331245457680007303974835668255752165827344595866808928714778492127636243898135363554607754245967562881266857500073744634468895381161971743659766292514187579170832426243360101173973018288191975973560954159168858892510107295824497183696853156801497694175358346760228569063990150715078645687595871478857754076149525232615834670358313819897292563548036979896751520633305737047103151848242300516214398832468693267372817958856248967978319674137107053288471391177230310097407447264099170548768063903369605415810212845)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [565743269008124490609778213292904099344064421701676135,69061349694183322080621658304673457325366921817293,1029081011371982306607765687004374057643287,15334501987246703441299926587960712,15334581266189710191878324880338320,15334502018679807895060200500948472,1871887450353071982806760877562,960751495575144965538719919612,93542706484956529350811364373713233415142390918655]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 15001903020700783990912187437432862395256522294784623828395204574449924570325825348982725540549532013961109519537907395524507845090224579836351704209972587393490997717820607538988956751822953854896076062935390777907361829061974833927717485520803657215073152859238650587895077333361323254701121204377454430070459992297577733293785910629235603740907674246127059040009105511926201345629886242784393659444238159031090295321924861648976202312389451386809754875670381019088538792025433945718909632173060203158532267597737331269034677500331162774092422490051990076845378690672571275924334324558707983843247819613286432450727312662321711602942818873642143012270891271693266033528683428524196308095413523401529015165034003957050961920156704174196816124104556473567012805088990476908596848489765279741525470409937853188491176791237745802709724209982438140897671478533337545575224842478874623883458274341949988458328635614842606518387092739202949246771804881508775231477790533363035879822364392800751836314203930056141241785920227021445294577726160583522670114784711967734251216289128809102546570673507342529908943090420390202245459481192412163481917804583295178516124974216176455567396751198968522842608925034149735876412359564516194921830060470313539735939934285091497497383462870251294543154222068742808239239404275382386521623693002424572449405786548631229174230774809090510948859780795470071302937207010932174369402845578843385449044497684580378081206521134190810270299421564687532355887544687242609439390206197807968552447691724677340108004618514968660713124941223407651569580152610426164186031319362129422443911417946486444772145711706277338978535737089492440244266317861893068980245321694211772571144494129440165566593682671181884039954752928619402734160580209903500601771025844317758576043156306749778134760548606814379170632072342705867049781579565276028414622052417662225540514871718115656527531739179659885028400270930516988161053710010891794914155235357037964935556814371396432761333876579428031110100814040958778734220799200794568312525817729674609893087778148266692700121543944955592315284409237362431157305811173749719485175778380441016832361921081087570372900991531845945135619516256737382495890588171889550095573603116995916849131188938666878175487974845358738097649499589499431234914425387773331241463548113904936466318194141282815406616269087094474851384857574732929829980241489010031246557769036698440550396114030147861634819410515539178155332033490243404157959063657956606706327529694504764352019264994928963706287951890204229382143038226141434863612304384549199715202869156243781485263018716525745553309012625252189695184932825132890194295851923842416070839398756980792776105889143871968671691236122212207090948682898891430326844263488)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [228501885939340344686473129]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 426 s47 28160 (Replay.Compact.unpack 426 28160 464944890708171616465543417025972828525280280505582699146165961323336560213332737279536287863473703348769820826413433643896201740500708989724057134763800184888220397093239624315869861800537222629900983778481630383998500240541889384699723819989957809427646105927580677616856683024559983118156366754155114829082086496039707169003256708311285041389343223439455866894368083267595450105107776946087019002771199563107241862879187111448306539520089843020990384082639568324009366854452269915349774029331793778048422529841196006579225031599509986096205622997865127797859475920206522322589226560673678223716545733612860834112799657355220673014404598433244524153585829526337914434583933823422969517372829285578910242530572452176197432601709031339302549867359712466998918939566434048823618450050232020115605194351313073698773563110370605621547075122617311299610299815355544314431056599047001980315934562967721612678821734238760074702811226420455667507022914127481031343713923980682750116013039461271537522747443994140969807382229778092215562626698915983903913920696416128557223405665741835569564449814926680149702084683205826030773582301244810505573556254275380942233397079428698105308482185685240210241611057327557719944319984130255744575889849751865614306808270972030754017251605529425248983658301640145803372879839932670635188236982396782801036820678197531919177840594916944360584681436329300849456320264733444930215785396453870396709336226436618447457057931707447573747310362605179204643208876690902575847185917048623976879816836100385879982157957440067794656361660521679876519627059023187140543168502624099583310197122599654415198724735012870376743775583215219756064368307041367426528850544671171376827386675892903402522960773573807191349034810926693960323747798329103499295743558753868650060691510476838518919535578189234191815732149176390364325336110892123167436912482126500760938596243856581359037693644796319305090125102596975387059346568926325659813010375279115960321397121227689100985501632436337355563735959291244240055236688525971625026975003185231660259052956717907289971665670086413339871044746692116817242887706181986191049966146279044771122181360089249297366351773491940684770468496490243620657676559711888395848667509551866931448215590382979906505525643858159684423818857181069060845706056044416298364685)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert033455.Roots f) : Sat f 784637716923335095479473680436259502469834233088250478592 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28585
  rw [show get s48 28585 = 784637716923335095479473680436259502469834233088250478592 by decide +kernel] at h
  exact h
end Packed033455
open Q7.Orbit033455
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have bit1 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have choices : ∀ i : Nat, (784637716923335095479473680436259502469834233088250478592 : Nat).testBit i → i=29 ∨ i=45 ∨ i=52 ∨ i=59 ∨ i=101 ∨ i=189 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (784637716923335095479473680436259502469834233088250478592 : Nat) < 2^k := lt_of_lt_of_le (show (784637716923335095479473680436259502469834233088250478592 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (784637716923335095479473680436259502469834233088250478592 : Nat).testBit i.val → i.val=29 ∨ i.val=45 ∨ i.val=52 ∨ i.val=59 ∨ i.val=101 ∨ i.val=189 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
