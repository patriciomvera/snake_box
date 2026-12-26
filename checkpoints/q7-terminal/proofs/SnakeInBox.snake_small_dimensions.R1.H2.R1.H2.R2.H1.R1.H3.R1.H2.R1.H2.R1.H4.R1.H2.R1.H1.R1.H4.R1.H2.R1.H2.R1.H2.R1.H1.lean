import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012447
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 34 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 34) +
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
      rcases Bool.eq_false_or_eq_true (adjacent 34 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 34, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 34, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 34 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit012447
namespace Q7.Orbit012447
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
    (ports : Ports p a b c d e len = [0, 34, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit012447
namespace Cert012447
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
end Cert012447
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
namespace Cert012447
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (leaf 22541666164741)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40134926016521))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 110511187370117) (leaf 110511187435657)))) (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676))))) (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600842271574514024582))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (leaf 7674638256168252833928) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 116008611373187)))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403)))))) (.fork (.fork (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 46731190509573) (leaf 83418980840614172431630340)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 99516071190675) (leaf 117108257235091))))) (.fork (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (leaf 7822122132367603810436) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (leaf 47830433718291) (.fork (leaf 47830836387863) (leaf 84023517546404981246148614)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (.fork (leaf 118207768879251) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 18143619751945) (leaf 31338296188949)))) (.fork (.fork (leaf 48930482233353) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (.fork (leaf 84122774184073) (leaf 119307280507029)))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (.fork (leaf 50029859676187) (leaf 32437539397651)))) (.fork (.fork (leaf 50031738724379) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (leaf 50031738707987) (.fork (leaf 85232590831888008332066826) (leaf 102815008776339)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 6862900449933387776138) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)))) (.fork (.fork (leaf 8043618171440365453450) (leaf 8043618172539877081226)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069837) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 18143888187405) (leaf 33537050976269)) (.fork (leaf 51129237020685) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 34636831121435)))))) (.fork (.fork (.fork (.fork (leaf 34636831121431) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 122606352326811) (.fork (leaf 88521357582479) (leaf 105014166282391))))) (.fork (.fork (.fork (leaf 122606352326807) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 105014031999119) (leaf 122606218043535)))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (.fork (leaf 35736342749213) (leaf 53328528793629)))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 53330676293663) (.fork (leaf 18143888220177) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (.fork (leaf 8265006124671624773784) (leaf 1335331)))))) (.fork (.fork (.fork (.fork (leaf 21442960056323) (leaf 23641983311875)) (.fork (leaf 23642117529603) (.fork (leaf 28040164040707) (leaf 87650737709102135901454371)))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 98417767637123))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 24741763391523) (leaf 55528088969251)))) (.fork (.fork (leaf 55528357404707) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 55528088969221) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412490009117514285188) (.fork (leaf 8412526040113757855876) (leaf 1368103))))) (.fork (.fork (.fork (leaf 25841275035683) (leaf 56627600613411)) (.fork (leaf 56628003282983) (.fork (leaf 88859811120685952352403462) (leaf 100617059360931)))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (.fork (leaf 22542605918217) (leaf 57728185999399)))))) (.fork (.fork (.fork (.fork (leaf 57727112241161) (leaf 31338833158153)) (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 1400875))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 58827831894059)))) (.fork (.fork (leaf 58827831861283) (.fork (leaf 102816082665643) (leaf 129204361715875))) (.fork (leaf 129205167055019) (.fork (leaf 8633859947400709554314) (leaf 8633913991695816810634)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)) (.fork (leaf 1417261) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 59926403964941) (leaf 59927477723173)) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915728511147)))) (.fork (.fork (leaf 130304007577771) (leaf 1433647)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 97318524477583)) (.fork (leaf 131403519221927) (.fork (leaf 131403384971431) (leaf 131403384938639)))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (.fork (leaf 35737416622121) (leaf 62125695688745)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (leaf 62125695672361) (.fork (leaf 35737416605713) (leaf 62126769446957)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695672337) (leaf 35737416572945)) (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 62126769446929)))) (.fork (.fork (leaf 8855301943827497320616) (leaf 1466419)) (.fork (leaf 63225878470707) (.fork (leaf 63225878437923) (leaf 63225878437907))))) (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667)))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598867) (.fork (leaf 103915996995749) (leaf 103916265447589)))))) (.fork (.fork (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 103915996881045) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 101717107859607)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 66524279136281)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 136901614297241) (.fork (leaf 136901614280857) (leaf 9150449853405299277976))))) (.fork (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)))) (.fork (.fork (leaf 94905178115550791936065562) (leaf 105016045559963)) (.fork (leaf 103916399583387) (.fork (leaf 105015911211163) (leaf 102816351084699)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (.fork (leaf 33539064438813) (leaf 68723570860077))))) (.fork (.fork (.fork (leaf 68723570860061) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 68723570745373)))) (.fork (.fork (leaf 139100906021045) (.fork (leaf 139100905971885) (leaf 9298023808194401632412))) (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 35738356244511)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148511)))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 96114251527134608588390430))))) (.fork (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (.fork (leaf 140200551866527) (leaf 105015642808479)))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 9371810785588751483038) (.fork (leaf 35738222010417) (leaf 35738222010401)))))) (.fork (.fork (.fork (.fork (leaf 70922862567481) (leaf 35738221944865)) (.fork (leaf 70922862567473) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55531042021381)))) (.fork (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117111747289221) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (.fork (leaf 6912925767) (leaf 5839052807))))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (.fork (leaf 15503909063) (leaf 14430036103)))))) (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933166964805)))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 48933703852103) (.fork (leaf 44535120453641) (leaf 57730333745223))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))) (.fork (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (leaf 114912455614601) (.fork (leaf 128107668906183) (leaf 119310502125705)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 14698537163))))) (.fork (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 51132458688581)))))) (.fork (.fork (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (.fork (leaf 114912724082829) (leaf 121509793849541)))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53331750395977) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 8855446076609906966728) (leaf 1728595)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515))))) (.fork (.fork (.fork (leaf 63228026216531) (leaf 63227757748243)) (.fork (leaf 63228026183699) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 119311307530437) (leaf 119311307530389))))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 117112149942421)) (.fork (leaf 121510599237829) (.fork (leaf 119311307415701) (leaf 121510330671253)))) (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (.fork (leaf 122609976533143) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 66526426882133) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 8265118743802991411352)))) (.fork (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 1810525) (.fork (leaf 53332555817045) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 53332555816989) (leaf 68725718605909)) (.fork (leaf 51133398294557) (.fork (leaf 68725718605853) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 51132995575837)))))) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105180088500219139439820828) (leaf 105181121517887267174711324)))) (.fork (.fork (leaf 139103053766869) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (.fork (leaf 9298167940976811278492) (leaf 1826911))))) (.fork (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 53332690034719) (.fork (leaf 69825498701911) (leaf 53332690001951)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658223678075989245982) (leaf 122610245099679)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918371161129118) (leaf 53332690051153)))) (.fork (.fork (leaf 53332689952801) (leaf 53332555800657)) (.fork (leaf 53332555735073) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 1859683) (leaf 63228831637603)))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))))) (.fork (.fork (.fork (.fork (leaf 133606166782115) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280644)))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425509) (leaf 130307497681093))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132901) (.fork (leaf 128108474179749) (leaf 134706081079461)))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 61029942616135) (leaf 61029808136231)))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)) (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 135805189808295) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 62129454243881)))))) (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (leaf 9150666052579048063144) (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084363) (.fork (leaf 59930564976683) (leaf 61030076801099)))) (.fork (.fork (leaf 67627415068747) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 130307900334283))))) (.fork (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (.fork (leaf 62129722712109) (leaf 59930565189677)))))) (.fork (.fork (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 132507057873125))))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 132507057823949)) (.fork (leaf 139104396091597) (.fork (leaf 139104127590605) (leaf 139104127590573)))) (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476))) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856929895)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203907735787) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)))) (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257)))))) (.fork (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129856716849) (.fork (leaf 62129722695761) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 141303419363565) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 141303419347121) (leaf 141303419314385)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))) (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (.fork (leaf 140204444672243) (leaf 136905775538407))))) (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (.fork (leaf 70926621024313) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956300009) (leaf 141303956185305)) (.fork (leaf 141303956185273) (.fork (leaf 141303956054201) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 69827377979507)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204713140467)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (.fork (leaf 9372081034554964132026) (leaf 2072701))))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768221) (.fork (leaf 141304224768189) (leaf 141304224653533)))))) (.fork (.fork (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 139104127525053) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (leaf 69826438225983) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985919)) (.fork (leaf 141304358953151) (.fork (leaf 141304358887647) (leaf 141304358756543)))) (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023808625)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 141304359002361) (leaf 141304359002353)) (.fork (leaf 141304358969585) (.fork (leaf 141304224751857) (leaf 9482770506747171569856)))))) (.fork (.fork (.fork (.fork (leaf 9482770506746634698944) (leaf 9482770504547611443392)) (.fork (leaf 9482761497348356702400) (.fork (leaf 3162371) (leaf 3187075)))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675))))) (.fork (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (leaf 3383707) (.fork (leaf 3178761) (leaf 3227913)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3244301)) (.fork (leaf 3326221) (.fork (leaf 3211535) (leaf 3244303)))) (.fork (.fork (leaf 3326223) (leaf 3457297)) (.fork (leaf 3522833) (.fork (leaf 3358995) (leaf 3178773))))) (.fork (.fork (.fork (leaf 3227925) (leaf 3277077)) (.fork (leaf 3227927) (.fork (leaf 3326231) (leaf 3408153)))) (.fork (.fork (leaf 3424537) (leaf 3473689)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3326235)))))) (.fork (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3359007)))) (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (.fork (leaf 3359011) (leaf 3391779))))) (.fork (.fork (.fork (leaf 3195173) (leaf 3326245)) (.fork (leaf 3162407) (.fork (leaf 3211559) (leaf 3227943)))) (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3375401) (.fork (leaf 3408169) (leaf 3424553)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3522857) (.fork (leaf 3375405) (leaf 3391789)))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (.fork (leaf 3359023) (leaf 3408175))))) (.fork (.fork (.fork (leaf 3522863) (leaf 3359031)) (.fork (leaf 3211577) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (leaf 3440955) (leaf 3473723)) (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3211583)))))) (.fork (.fork (.fork (.fork (leaf 3244351) (leaf 3350935)) (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3178821))))) (.fork (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3260741) (.fork (leaf 3293509) (leaf 3342661)))) (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3490121)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3342667)))) (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3375445) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3539285) (leaf 3359063)) (.fork (leaf 3424599) (.fork (leaf 3490135) (leaf 3178841)))) (.fork (.fork (leaf 3359067) (leaf 3391835)) (.fork (leaf 3490139) (.fork (leaf 3539291) (leaf 3178845)))))) (.fork (.fork (.fork (.fork (leaf 3277149) (leaf 3244383)) (.fork (leaf 3277151) (.fork (leaf 3318163) (leaf 3375457)))) (.fork (.fork (leaf 3408225) (leaf 3473761)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3375461))))) (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3359079)))) (.fork (.fork (leaf 3359083) (.fork (leaf 3457387) (leaf 3211631))) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3342703)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3539313) (leaf 3359091)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321)))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479)))))) (.fork (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3506559))))) (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (.fork (leaf 90119) (leaf 1138695)))) (.fork (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 10200743943))) (.fork (leaf 10201653272) (.fork (leaf 10469212167) (leaf 10470088732)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11677319175)))) (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (.fork (leaf 12885426183) (leaf 12886007872))))) (.fork (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 14228185172)))) (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301927012) (.fork (leaf 16643981319) (leaf 16644104312)))))) (.fork (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 10469212171)) (.fork (leaf 10470121500) (.fork (leaf 10603446283) (leaf 10604339230))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1695755))) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14227767307)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 15301959780) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 105562780467216) (leaf 13892714512)))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176)))))) (.fork (.fork (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 86871887822876)))) (.fork (.fork (leaf 92369446043676) (.fork (leaf 95667980976156) (leaf 98966515908636))) (.fork (leaf 105563585773596) (.fork (leaf 10469629980) (leaf 13892812828)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (.fork (leaf 136349911810076) (leaf 138548935098396)))) (.fork (.fork (leaf 139648446742556) (leaf 92369580261406)) (.fork (leaf 95668115193886) (.fork (leaf 98966650126366) (leaf 105563719991326))))) (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))) (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 105564391079976) (leaf 11274936360)) (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536)))) (.fork (.fork (leaf 125355600674856) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 98967723868206))))) (.fork (.fork (.fork (leaf 105564793733166) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (leaf 125356003328046) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 139649654702126) (.fork (leaf 105565196386356) (leaf 12080242740)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 12885549120) (.fork (leaf 13893107776) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696)))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15302516836)))))) (.fork (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (.fork (leaf 16913129596) (leaf 17046683727)))) (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
def trieRRRR : Replay.Store := .fork trieRRRRL trieRRRRR
def trieRRR : Replay.Store := .fork trieRRRL trieRRRR
def trieRR : Replay.Store := .fork trieRRL trieRRR
def trieR : Replay.Store := .fork trieRL trieRR
def trie : Replay.Store := .fork trieL trieR
def Roots (f : Nat → Bool) : Prop := Replay.Claims f trie
end Cert012447
namespace Cert012447
open Q7.Orbit012447
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 34, 36, 56]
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
end Cert012447
namespace Q7.Orbit012447
open Cert012447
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
end Q7.Orbit012447
namespace Q7.Orbit012447
open Cert012447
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
end Q7.Orbit012447
namespace Q7.Orbit012447
open Cert012447
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 34 36 56 = [0, 1, 2, 4, 4, 7] := by decide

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
end Q7.Orbit012447
namespace Cert012447
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 19, 35] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [9, 15, 3] (by decide)),(m.upC 11 0 [9, 15, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.upC 11 0 [3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 15] (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.upC 13 0 [12, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.upC 13 0 [9, 5, 29] (by decide))⟩,⟨(m.upC 13 0 [9, 5, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [15, 10, 30] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 30] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 0 [18, 24, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 19 0 [18, 17, 3] (by decide)),(m.upC 19 0 [18, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 0 [18, 3, 51] (by decide)),(m.upC 19 0 [17, 27, 3] (by decide))⟩,⟨(m.upC 19 0 [17, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [17, 29, 53] (by decide))⟩,⟨(m.upC 21 0 [17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨linkRootsLLRRL m,linkRootsLLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [42, 44, 56] (by decide)),(m.upC 40 0 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 0 [44, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 13] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨linkRootsLRRRL m,linkRootsLRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRR :=
  ⟨linkRootsLRRL m,linkRootsLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLR {f : Assignment} (m : Model f) : Replay.Claims f trieLR :=
  ⟨linkRootsLRL m,linkRootsLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsL {f : Assignment} (m : Model f) : Replay.Claims f trieL :=
  ⟨linkRootsLL m,linkRootsLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLL :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 51, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 60, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 39, 23] (by decide)),⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.upC 59 0 [63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 45] (by decide)),⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.upC 62 0 [54, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 30] (by decide)),⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.upC 62 1 [63, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 59] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 3 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨linkRootsRLRRL m,linkRootsRLRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLL :=
  ⟨⟨⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 2 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 9 2 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 16 0 (by decide)),(m.bitC 16 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 17 1 (by decide)),(m.bitC 17 5 (by decide))⟩,⟨(m.bitC 18 0 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩,⟨(m.bitC 19 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 27 1 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩,⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.bitC 30 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 3 (by decide)),⟨(m.bitC 33 4 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 0 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 44 1 (by decide))⟩,⟨(m.bitC 44 4 (by decide)),⟨(m.bitC 44 5 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 50 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 52 0 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩,⟨(m.pairC 4 1 13 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 19 0 (by decide)),⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩⟩,⟨(m.pairC 13 0 31 0 (by decide)),⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 31 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 38 0 (by decide)),⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 59 0 (by decide)),⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨linkRootsRRRRL m,linkRootsRRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRR :=
  ⟨linkRootsRRRL m,linkRootsRRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRR {f : Assignment} (m : Model f) : Replay.Claims f trieRR :=
  ⟨linkRootsRRL m,linkRootsRRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsR {f : Assignment} (m : Model f) : Replay.Claims f trieR :=
  ⟨linkRootsRL m,linkRootsRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRoots {f : Assignment} (m : Model f) : Replay.Claims f trie :=
  ⟨linkRootsL m,linkRootsR m⟩
end Cert012447
namespace Q7.Orbit012447
open Cert012447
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 34, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit012447
namespace Packed012447
open Replay
def s0 := Cert012447.trie
theorem start {f : Nat → Bool} (c : Cert012447.Roots f) : Good f s0 := init c
end Packed012447
namespace Packed012447
open Replay
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,81366276542479,151735020720144,46182978195473,151736094461970,81369497767955,151738241945620,151742536912917,310099059052566,327691245096983,362875617185816,327692318838810,362876690927643,362878838411292,433247582588957,433251877556254,59379265671201,332092513292322,340888606314531,464033908625445,340889143185446,464034445496359,393666775060520,464035519238185,85771840229418,94567933251627,94568470122540,112160656166957,367281180872750,376077273894959,499222576205872,376077810765873,393671070552114,499224186818611,19596021812,27651706933,23354118198,27649085495,55572729913,57720213562,62015180859,53959954492,57720410173,62015377470,62015639615,57718050880,62013018177,178140481753155,195732667797572,230917039886405,160547220000838,195734815412295,178140479787080,230921334984777,230917037920330,459649822396491,477242008440908,512426380529741,442056560644174,477244156055631,512428528144464,459649820430417,512430675628114,477242006474835,512426378563668,398961164933269543421546582,55572861015,58794086488,63089053785,55033827418,58794152027,63089119324,63089512541,63086891102,34536232497912903700576,178141555495009,204530908565602,178141553660003,204529834561636,169343313154149,239718501879910,204529832726631,459650894303336,486039175204969,521223547293802,450852653797483,521227842523244,521223545458797,21745864815,25503961201,29798928499,21206896757,56109797495,59867893881,64162861179,55570829437,32174977212080062009470,208931102888063,195736424386688,208930563920001,490440443531394,477245765030019,490439906529412,472846644777093,490439904563334,543216462696583,208932176760968,204533591281801,208931637792906,490441517404299,486042933760140,486042931925133,490440980271246,490440978436239,34536448719079703908496,244119770468497,244119231500434,525629111111827,543221297156244,512434432610453,525628574109846,508035312357527,543222907768984,525628572143769,543220758188186,244120844341403,239722258862236,244120307208349,270509660278942,244120305373343,525630184984736,521231601340577,552018464051362,521231599505571,525629647851684,525629646016677,516831405510822,31947657383,33021399208,31410196649,31409672362,31408623787,33021464748,31947067565,31946543278,31945494703,33020809392,33020285105,33019236530,26577834163,26576785588,22281818293,3664450022650534889795930886326,66311590071,67385331896,65774129337,65773605050,65772556475,67385397436,66311000253,66310475966,66309427391,67384742080,67384217793,67383169218,60941766851,60940718276,56645750981,302267762492004626020765894,274910391472327,266113224184008,266113223659721,274909317206218,274909316681931,257312835670220,556419732115661,547622564827342,547622564303055,547622563254480,556418657849553,556418657325266,556418656276691,538822176313556,538822175264981,538817880297686,279308438048983,266113761120472,266113760596185,279307900653786,279307900129499,560817778692316,547623101763805,547623101239518,547623100190943,560817241297120,560817240772833,560817239724258,543220758712547,543216463745252,279309511921893,274910928015590,274910927491303,274910926442728,279308974526697,279308974002410,279308972953835,270508584964332,270504289997037,560818852565230,556420268658927,556420268134640,556420267086065,560818315170034,560818314645747,560818313597172,552017925607669,552013630640374,30507002302834934255472677865918713,379611858025047785011482875,25962752060549764298613802255945981,25962752060549764190503218990452991,3723878398533908715133967536385,33649887875507965694211,33946116849130403926278,295012731564574974149792008,25962752021863252519119547878773002,218841106616742743149580557,394127675786517427570020624,295005647204103767823323411,25962752021863695240977312612389145,311907879299243541086212379,23909610725211147211036,2416152862,4026765600,6174249249,10469216546,36780085540,38390698278,40538181928,44833149226,3490025772,4026896686,7248122160,11543089458,37853958452,38390829366,41612054840,45907022138,129757137703227,129756063437116,129756062912829,402469848453438,411265941475647,398071264547136,398071264022849,411266478346562,402469311058243,402469310533956,411265403556165,391704363136410020340699462,391706724319651455163306311,31289353326164871090504,33650536567599693697353,394124871286943072905269578,33945864629959086248267,191337842970956,200133935993165,186939257491790,200134472864079,191337304002896,200133397025105,472847183614290,481643276636499,468448598135124,481643813507413,472846644646230,481642737668439,226526510551384,235322603573593,222127925072218,508035851194715,516831944216924,503637265715549,508035312226654,516831405248863,25962752060549764190503219527389537,2525699939344351588937154498914,25962752060549764262585005237047652,110874169702,86178107751,2476177510334501902959153615208,379619974628471217820340590,93181881081063554290827707446968378520659747344753,305892768649057683332469107,257527913381994995692802421,2079954478262363281442927645046,2079965361398734984301899256183,276870726549865660946780537,104431063418,116241502587,19797899952565706490440786109403518,111947911552,102821106049,110876397954,1399406601705811616492400286812954677154183,20203726429766389912307142815322509,295012141304800008190693774,114094936463,4209126706414113260082641113488,29856974723800339790458176694391185,24339961233939865276169993920582034,461828554846805744978694548,461828554846755158853521814,473913975381508598435877271,2476177510334555939557612818840,494455678061052546466845082,115708039579,24339961177120203982164849943744924,23041778044314926414897535674814878,3644784427818549221701916823967,2416735834053376898483818205600,3723878398829110705291095970209,22068380863841420033864592079065506,2476177510334592010144664064419,116241895844,102822875557,116243075497,301056917940763964056211883,3793203039553154290014651683244,5709682305685905030576451060872606052309701037,2416735832577565334771339530670,291385511383846930658562480,36750364204313750999474,461828554846805749273661876,278084965896596592349352374,19797493857452180194914308276294072,33650536567599694778809,31288614639056880046523,3268312835528038054057002471869,102823137727,102286266817,113023685058,102284235203,110874038724,2436495720376259463441191375301,297423793991242605182685638,28042366043830084112840,229723062631056051436032457,102284431818,3773395991840173693419877044683,696981374102783336584288512231770890441164,110337495501,3119763651097492908273139454414,696979375635865440794415236090395668845007,478750269027835068952154576,484784271504135513069195730,102285480404,696981374102783342633197795423551758406102,3819501137640591832,696981373615926277934134157719443315626457,308304126367774272855937499,113022505436,27747218134252147839454,3783299521305122794240196153823,3783298312084155274431668621796,470287788290532664729211366,105505984999,8600633083084023788327799076557289,470277161668759962972721642,67797605706495997883648211980384342510,301058836672367999631790575,301055294375075096216506866,84567036404,3119739471842978618173023195637,664302963572076130396118206641637491347958,4549880197891332220594522149683449109445480951,102283776504,24015571433298488652639064568369657,24015492190628864552925920927945210,696981374102704108421036125896660724355580,105505788413,102823268862,3793203041324257920264383107583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6870236844382521005718133252868288409057643703014782439925477175869132382708716328388186471151155445230169388282993597088262691517557404416899333535461890046818417094994126023789611473829184608430998462366832048435563257351403886612202817464585965284688863696217649909228185032493397549803698967261881457762767716404702499122612360883802383293790965913818814143043007366773682062957344973598306812983075336676838911541430605274076231934429323620292959460684869652411194835589438566030872694138779016775277027791755849876609531589629868466532285869912260842940333670825988221284102949649417659047399716504978380382384606904728282062553224697163975262067910233303383161173596293014018124756355051860699458853493984619419523663110423075929667308350864833791298991554848519696923191049420173440582558383206141338212499224439155087633502124911950523412425803790334314535811438770747201408711098084952504248392841444031932465014535181541060774591533440696995620990600162030263451555826804840162941607458508364044144985284832265504663700917977585946225452888463586045548718248543736732946221604519423211344764140188471641486739412084652059439473696004278280461407644475835264037770637006409426108401210504578736642400969891084632188739152649662625701052826129663402947352533312454769327845311968617572208759317065339573438256573205951000553118144225471037281778042058615340923214067807382945588276455088352005197625352804914810533672707517061667333071618413972751025574027086806287878853511462967349028641357777661324642265010509319147026886869938817470824239484685924223334885895307530166682918730915570983981712783001234675306208789238577476562539728476744946319373594929069564392691719596679043917202929973064168131656363922625154664909104188725663963280435983300913356360621211332135184048577955085423773423135468783925667024566805695934444674541130079137793235753209867312391795037441370074460596420226112295758100181820520927603098402082341077278301419736070130691044867675714157525692866011234301947641960340727069637245050168791252875308346789924342106419131332616232833724972456311721328530112575404956037586086713094891555811022011795494424324701762283387535254715230021421986032151735640318139501090622927090078332235450402376479381654989749829387017859954393474931693833935386088077331409626469196786887551444956679809497120147464556406024531043879341650956751163613659756661284847809423872340659152997261022453662233705726594665987074301576601674729772478826902641405442239738254416515105913740733657691263419149159447054285972774794612659239439837425398236167933090899543173698314060390866232561198877038995538400992718794792849544939772099694366621759626660371063582533771337155073033277427593475763220025475626434227811002868549337425089945682227460948494477326875184334978174084979930556050866266956648647661221322844428513989333095072706246980004730221834871953847535001872020968060994162170519956125574318263641972426785586688228136857905511764463593849603386408399871453418988419839505481687765208863565992500729909307406356198201474800438014012422149918605590132964938661299679063299815393666370140403720772220416880192894278633201508214810557665888498626195883683456880752720759551768185673958819414290418633669045887204201514215764789215790571314344702901657485718659146169963099119164990474262572569453994573983513072220200124408437920029845606821550246536931378204780486977245644861842162985727407421709930071908136583494902714731396018322572144645930567157584977079155338872682994305733249173282235154412928217206308981817977128787384964954622558792498426104200318798557259471150448202939260392674073491189125360720898200728114040320672955047737806526261759259044666541095233671276664209319912186858860995649309483988434949697128322087766375261363961628014327138097709759026858016310128142787206108136605214263951105041170858155055543594233226360508057175110635021288940875220569921499119961809936278369862632161729124539975904122896814906256844279506576305827120732962868431357935855753003905708989970375029136845849713219830567425166803358773095924450659065547869592941250574799410228384032345739463389722147706858212827371179021861487277208506155558059552811187972174246082372573099879097409577247526171927644615563337418452257772435061068790648921778070684505696717981159907068918183039082355603325744209886964612664237811876381912996509652238611365895025819645379046992745312493393898525775888386)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3763492480381354750471275680259,10304702164991478401066422056653318,111948763655,28883300220580992939598538756723209,301056475002715806500065803,102286004749,106577957390,111950074383,284130628156466261864092176,3525797111177821447951515521553,37634727005355653272082,301050276302176920407773715,116242289172,203122561411852428332896789,295012731672674566863458838,308303240906033340366393880,1881880445346907620353327534617,101211345434,46773449806549502104435078530350984275945695023647,302259054529800367040696866,34536232493505190302244,297430878405763610013012517,3169281252668854067275066937894,2436495720376259463441191572007,2466273982050450724810612576808,36749283289814641971755,302259202175839138057359917,308303240906033336071000622,308303093296051949375623727,37634654943360616010288,114094805553,696981374102783336584288512231770889916979,37192671561568915329589,302266581756288516842918454,37488324078818037895739,37193104116044647141952,33650104160455031427650,25962752060549764298607202233389636,36602664210315653419590,25475914766626949163754738743677512,101212262985,23041728504950476403144989771960907,696982703330798953933988280747377105998416,30830530399284500837764638853993041,3109780340941191454815375233618,308312391481982579375968853,99062551126,301058836456188620449813080,4594126867935236703,3773395991840173693417729036896,70456386216624323759461067773664432740,4090301387899555467252321817190,111946928743,115170382447,94768239216,212693275032706821076412092781055185521,461828554846790351815905907,3367340786149004507199608328820,37635916008439206875768,30992789678531565930422283925426809,30992789678531565930457468298039932,116242420349,479948568225676996370371199,101210690182,479958604479581744309408392,400169500385016218778800777,70457359891139638563532955323616924300,250275687007998150288773773,110873776782,86177714831,115168023184,3733781910583005487027845075601,696982703006230821012279327862065770959506,25475914766627096899847914417197715,308312981777792938081489556,461828407164757958756635289,302259497341767518455141018,301058836672297609680687771,4248764971648702732978275488412,22716853402797709424417319644861086,3783299521304960605267365434016,295005647204108173386584737,114097164962,4209150892753042071183292895907,29856974740725743986936139279012517,115168154279,3119720129029576518541408604841,37635771961429442106027,2047375332365407694500056957029573159162540,253228318989209752806616308309103350450,696981374102783355927101626065835537732275,2436488466673677722497690833607,696978715322273227601225813210044405650237,691534197451419366315262964140858274222911,6302352075800054108463002995095824632345237677539203650372,195868859424670205243167557,27585315141253940271372237661836107,101209379660,3724034350850136802817633686350,3723878398533908723922275439440,3723878398533908688737902826323,116242879316,25475914766626949163759140548285269,30830530399284500837764638585557846,3733780710070000138483015848791,28558900489821458297999871284515672,3763492480676610742045980365657,4129898543899848922489097163611,102283252572,3773352469772257303688145933149,2436495720376259463445486867294,19797682029174297879332136699007845,25475914764209097614608468057953127,19797682029174297879332137772880747,23041728506161468258095874416710508,30506011840789780536692826153063277,85080734083956028483959120700346536815,3367345621852282965716307153776,2436488466673677724694029636467,3783299521305122734857977959284,102821303157,696982703330828645146361929322973008728953,696979375635865440794415236090395400508283,37192365281608807650172,3783299521305122770042350048129,2080014525801965732134944946546010033034114,301049685988345562901713795,3763492480381408725488492254084,31289353326164871648133,32027223089113253712774,2337511298759113074572677256076,25962752089563983969367094224262030,2069166696128345225447508863902661367042960,213351479155282403686396023352931914646,3109780340941191465814249509783,25962752021863695313034906650448792,295009779797226819544519577,3763492480381300654490599134106,3763492480381300654491941311387,30506011840789780536712618435154844,25962752096817538850997489246409630,111947453343,3179160593728676871368181158817,113021064098,86177518499,3763492480381408776077034001349,30551267089131141829597,769322779111442630179926108677979297447571691882451940,16795736857446840422146617784964076,30551267089131142353901,167499523185941343421850579442901619711]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4155320766994279249379109458558514837650766589686970196418749912472387158893621494239359460151336878531404728568609185078036939632019920457972727040611838376542772726402105404045776673246699121808445532348158908749483008518325800346208024967767859457058426229068491507772329893968975321872278391426763365212691096974220704611205552097066956412362390992992315648935551879787934412973896337164165065868597865471581350574719030966329935487294463661055956347637989621027293542506347040541537717375931597213215697966965003581187997384518594341229092928805125368475923314960877017746595089324082569188252507644525404752822341281277399283964684991553280133342389618750395740974068880915602834243192192635089417992956345007880050885637464075292167852521711367941071385846879174396417975387740015061876081594485269621520150154922840468399423925118515722476925890482706471958696601788278381662588407823091669974584953498592047205309769736726557751872997215600620561393458575192684318371421136014064575254128442173526607109985922862274631835096952138510176680860651119627000159240562407121149956353139050471778515223812246129860930428172981254509955417995288263229402054223517389201953794018234874605313226031956110407545741674352257714530695340924842368810887113898734999009548627965689563508905781021597854637753838289707827347668750251690091347807840091436547557876507937407843637981144608418010462594421863064530193453648626187519594375760155427506850256314527400406705905203864967864519641396304991262409417129499289471581920251440215826570082922565912041979923798404914212010946208704378431766396444125648717569986994747922147200950954611169035708766523387419265735916120410757346640156853387749120725036756930146660861493166882165799777936584642493209551845427975325114278179895301685814213470461699100477173629166160257895029569541758907186074155800798641915972797390994964909620293155993791219651555929170203557066324039775226611034945253033588249748629178615700349892175410777840116292315974149926982340115282605083666960138983395277376046489175883507273961801646282720051222176581002318156545951340511593754235067528769757708927891337993898999982122471325060397746293536232456288187545287543977428113648809104375298773601501669115814248627763113793248728590150129840669325563542779214489298821411333075670324092551814074343385193653221013669468331679285751556073069377938163248640458565530391302113559917308625375317009607939866122622781976538976343792071926589876662556991360760748682182454890433460768056447082287080766538674463802831359000683026354203708727606939520093237384884058567158587579046684982400324018194317797839817196282601402837359215473506833967652899632458044127572187186155218439895506395546108564371741300203869369005552163717406974272428497494061147053942822556910295723236054605068130272464814494812614844797955457615382673473479962537072981428105924279172161233168366356394396555635946877595939580836865489123443579088472480578628528557076631930505881607132400536668283883292202921802112944165370458390368049200791100353574817026025689429243200210879428929408682288750466032299108152952792897150387040641082559750990221493765422207084169682737330122731519765307332038352878071840545325213767106870945779937701692292772277664833360027550207429917496597390964053935744044125474782697544599052472719292422082393239389930924123172855872290965394)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36749337333016075899935,3109852885197285618142229107746,67798417171261757632956485501488141350,16795736848983621761038069651510311,33588938105376699823949706722874412,2337511298759113092169426703419,16795736857446840421922313117570112,257527470516024240295744577,2109671086638215580390232003650,93912720993800165649560399294168685785709045781573,769322779111442634168827209035296447347193222180279367,2476177510334501825987165656138,93911472059502274191885511315592032712511353951310,305885979580639835958940751,305885979562621034839184464,114094019667,305894981663805400258057300,113020539989,110873252950,295005647186089369313842263,6302292206480938026442596044011271088311340766587774211174,305888783467465124878324841,109799773292,2080014525801965717620751525415156205393006,461828554846790343225611375,2416716485041508486718147040368,249922448552422044946299815446302037108,208705591065177247087144449388737107065,29856974723799011120428926998320251,37339633152170875229309,24583548243775866126092999677252740,696967412583903376551116235834102146798728,24015571418791378817272311907095690,24015403004543193405155310282773643,51628377755491844535636093130500017341298005889036719060456593,3109852876785534289526578058387,253892933046519699504816912899402798347,6302292206480938053666515274739061952192720937723679380839,93911472059502274191885511314706588996973295474041,2436488466673677744486849549735,17039478995369703277633752966431878823516476841,3464721781333927433084637719682554214622448856452660215789253475866097,3712370870569204194240925702877697974676141132136915680808092846377270842413390000229923381644262093483920172219848627711]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 51763555716951012404166184887703512190726835927389298560870013825905316693025299796526563613304196391733154124524841998350770103948258846181083789367883478601304998244680080002378360647764616017457459177153254428639351490733076324728657518105026605314486250413056172972919240199418397124576334201891872460751696376058458790013421231414720325024332154407917727596851012331307590771648665937786849622046758588543876923692770779116823919810377719125297483369364829870681709025732876352906608611211153586881238331195766473594516303696090321052397347860654101770015409096622836806526251616943627139376512874458354768895342870774922802328267852029280083285270292665367000218515528717337165577584787922708301187948661393446600733002359277287343771182620379465139623746238447535538451806329751407156212797547884243569833946111466095666567735458793804269641036571116405723562612842908631145551816036085642865425659137916159744712324801211669954496334196451707588134970695003675960126054783486077423363739593821848481564872052331371551336771561410417859997622261387986612367739294494591484465017454991809907164694079827813776823242445190209300615885374042249708512100217485048392817840419602977684994919487862862653860210582208407037849277782312278081070319197749367091991808358428734535459198781437895175807307841708825657442820701561795589556515460101098484371763607573601072108836034307433121525831198007237475272395426647292339858925109429166061144870322506394023180889348934224286391447032320556610440466713249968950301713969016438409356195058229836946584079331880679239917991971435689289376004844711422764661698620516511406320859397246528778411873126006290320899516623765950012019668311334197208220125463232748015639264540669343529199735596188773552986327625943759844287393497195285958093588110642120562539908995294574851006883901887324421102671457605663709684389516590610979434448408621703604226406141018581716542899300341894749391912496981944796729434698934614082610249392736366243368728167332897163841033771520502342927748010886596884513331173406951824767273979388398597277790500653049381747644077838396194912070537765306824159196154889390625393852976449281432156547764371877070439241272113045446331754010771539581465461669639830494245963273095950553998285973704052302557106243775260777935693703285046495090379937856796317464686411944790516736380682656116202057492289228727190746249959498546952695503666649187071868714646336681364822163229224615542470600350569817185985562574392898403426195534680445166776511759134943669740611588661734016027055967032106762945400146826256726599766254302383540011077901991064960415649108882957911018303900802642455955911660687005549218060683970211628088124307000951633869533500782959870360854885361286821361676121276799368584652983063523196756394525608156203324458166559589038637807537840101793062313945058092378652964400772020874134376661889787049697034041735105024685512831823266419721464)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3733781910583041515824864040614,2466199027616526871086307972785,116241766146,5397335743342004957008384139956039195459458825,3179184781248341394178352879370,23041728506159402222755220095014692,85080896313544063617944993504364599078,105504741159,305895129976429694563030825,11463802741638461205064149330228256430439700266,51629088914249694331027152342971419164612299441728104630228780,34831632655246777521966,25475944477188039748974511996180271,111949289264,2466271563903663596975080740657,2416744296976998214634350712626,1267801733813660860311990474564,297428516934256594264889158,696981374102783355927101626065837685217096,287123632921345234632269049637967238987,658865096222756303902391921652823510095693,30830530401702795198825277953578835,3723878399124258614864468776790,32470161148251430590296,99063207769,696973397761173752458366480077895551162203,1377629194593440915545604265296652741777255,28337009277541608232809,30992789678531565876407674893997930,2047375332365407684828060050179816663684973,454574999821002989960435577,29856974723800339718409370964760442,29856974723800339664249626398332795,5591214256882164843646451588202147848266225070962434250623,379620269776376397172643712,760344775311348191101863129189909919644567580491880336,37192743583977506772884,299836625972093283296221077,212694653909695332687798184981312804762,85080896283817780883480220993607145376,1257893374844260006642536716204,5709671402691565407028321741493552573827749808,25475786020863011220288324153808817,696981374102783361978372380764608531011507,93911650558020665022322260388848864767768226174915,28383054780555248997276921959519852438440098430603508264365303752190728167,6302304185312216402134957914699954677006911820133773023227,682521270343203064825476047872121619146202275753400319]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3577013571996246523846814785978924578375352003815566933539843151081461535014780509537468261820985197574442303875713769305495302133166573113977785340281607177958339022002228815040273368252627537681474922375718212753960232345984458881820459328912357955136484980508424521417791574581587720364286293432061173514416087174447410421426824069571322869458608750845632207882707444562123045077056969720260725916399009500973586798668919518208887777579456168680572774580745262360227956538488061025520786431406292565596385776328825323873345543602257580530814418578808336884578583382904218432805272801188747306051629830292000677883802974117063337790387116310158220798411181202215281671340500908285440705784329592957472394110094623930220227200878753343813030231407581710634660125435903095165971996731704470561012613039421652015593940596555645503583063906924685846249594791751059930477458663452751524235757046487381992172612416893763313501394836104719636201227989780875962946444046132737486866899427222761550346393002271494788691978650251248492390907694484503483619172209375387021659511915069020214599531148121048614257998464163187591229695911652136525517022723936653758000077679537480760631641506090748075028255069815043938200281908387742365197288566898442028415897453485077640847967292101823328060375431224318452878038373057402639803588686523668628558839909210260270545842970528083181484262734195174163475358226602467671905951964728004044564305971997202452482996243875684276169240816596986275505933568265781875114585662236571722973608120990175510429044107961160583897622779441930246672013939025797746764265563280528922886736777073514663772375362907267273491621276263926440620461822537846538682648204865631315972961237198273159283456115426494055161674652736410137588949650108055987578816856947963476591952994284867149412503582387239498580773113241132882467301810143972433554053012527588303400987210337903988493319879648382209407457556793741880020785840043040045368718907447723772237969978888430682278455429448576562010436954177197674851089953996239495873560135257048911040591312220886896614571905570070020930935101628325800405003172126616637179921041308690957651467998739674244332938134415400501335830489907017006352106270839099390599287234102276448121463488570469052368705595437006045022866237124343588230745569890589918038067481855138223921324468326683297007434217433518438174134583907731006082541593015779894913223232506735571590837062680727879000187579174549071612506562856845194526900507754022167122808227463013978507741032765961566561271787300238891054432993562103800757088433580195394067644178086529573221783416627497556729031206295428943867484078614301201549179496985724861775334833899044604971398838910400378462423992395198067513836788020408091749185674979964777089232569280525855811707653649330657419683728808438535043871382111748699789371947270965342680031220662530657997833347428626625975645795642188742722529570285966364569479834980052287003647073072889723502202996486052725019680466300019989026447344904195564)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [116241963072,29938104371886057809117016161916999,696978714916565614411619260651752140183626,114096773199,696978714916565619247766071659951260047450,6302337110022618790436580257897092461792302204081921235038,2436495720376259463439580764255,19959772940113096557003625862895713,23909826915584906827875,297423793991242611088889956,28337117550869238257766,23024274935508332681322,29856974733472189105270564448540779,1065678039078857287007594720008810947028783441850046573,33649779844097590302831,85080409535713575534448343484636207216,36601258895891119216754,20284846164662158320711406885869685,23909718829193849739383,166172485690399667443894345174160054395,696981373615926245292694270235690526578812,383168100815253521239532163320635263188547134939371645,3464771153100419061204357596546076509720095747567440449854765410982018,33059484033738884520068,3773371812585659403318149388426,23041728536384761322409794609125518,16772098722737419833344466591986353492928370831,23909772878986988361872,32321614270791040506002,3783299521305050712447506159763,696981373615698460698393135481845781010582,3763492480381300700669818607768,256314707179050564649097369,696970071039894946381681397786508253993114,33059375769200366688412,3793203041324257852086071236765,2416686261896018120985289529502,25962752079892577412450068075026591,285338963446067922303621281,37191446441718822901923,37191554706249824999589,102822353063,3793203037191682791817545259176,3773395996563116707419159271593,3763492480676610709047746140330,301058836672403184003356843,32026394321216353147053,25962752021863695313034906650319022,37486702611429177890992,470287197922664710911760562,3763492480381246595901639006387,459410703171527897864083637,212686865117708156677037263273415973048,276872350151616307126081722,276870726549887653323348156,25962752021863695313052498836494525,25962752089563983969364899496499390,22717170333583424789525594193959103,680637185043761743939122031412482794526912,30506011840789780536690616122513604,1125473186451626877995780006771354576774523099680020687,304684728561435151883966672,33060384698677232179410,85080734133505069652937873131429992662,85080734133502650030519274997690800345,244598398151462392337370587051221883099,25962752094399687247816819125557469,51628990822562457322605158256563630484995339507449193007847646,28558900523671824005096054224492767,6302382007354300432541973820406572077373035490078084208865,51629113452142761515822965255330941425793918793878442782136546,51629113452142761515790276879728342897233179688010134765082851,51629113452142761337384315291483357764947433506823242717239524,51628770170146625147979690216620374952246459931229953826658533,6302367049981213082237858582361076023639933746492992821479,6302310171625420832586843048442846865150992564594148808936,6302340103178730383810011678915319909122941965963774826729,6302292212328104383303896867288051761926535715420435290346,51628794672114519737969237701563288238519815362194100639406315,51628990831543750571743107569982763478095318560801740140484844,51628524925956544166598791591828655985842833988752660174903533,391706724409732243803740398,51628990822562457322719499114592110262930110523465151305652465,3763492480381408751883483224307,3644650234838908650420291541237,85080409446555291025279223808734009590,188758245818256041771140290495912909048,276870726712037031118575866,32174472690159777061115,32174472690159508330748,30108185147923100735741,32174472685761461819646,27451601799733551110399,34535655966782998518016,33945143970446965807361,34535439789602838223106,34535655962384952006915,29517817271173190392068,31583672463447323908357,31436639013189729229062,340930363327552033328273671,442485446296811935570008328,336094070185619924984600841,336094070185633119124134154,319167042135229309839874315,319167042423459685991586060,324003335781555780356020493,355439244482743809409620238,423142632894712303955417359,423138205676134613663029520,422944693235285405837634039995171471327197797326461778610062006546,253902021312832249476520211,406213243949297436000262420,297422908529495076428683541,151133585431458815287269654,297423793973223807016081688,1257898213499540007081870235929,3723878398533908730530352503066,3109856503562975099229216086299,30911660032861337989466484223645980,35049271596843900279592537636477213,454574852247050402700892447,493256788495342665231178016,493257378863210619048630561,4278468278593876283036271450402,4090253029095270880087980480804,4090272371908672979719595071782,4090296556919147956344774662440,4090301392622498481251604568362,4090296559280619463344416561452,4090301394983969988251246467374,4090301396164705704361229621552,4209143638755366494641562392882,115168221491,4248735956100614165207198210357,4248752881947676631531862563127,4248757717651027156438692469049,4129886453165805148516367046971,4129915473879630650048376543549,113023031614,4169524719433412293938318612800,475112864947218479671548226,475123491568991181428037956,106577566021,106578024774,106578549063,106579532104,484794307758040261008234826,484794898125908214825687372,109799381325,109799250254,109798922575,109798988112,109799709009,6302322144247012275083208700954190427442698652901958916434,6302322144247012275083208700954190426262107032184547613011,6302322144247012275083208700954190424196071695929077832020,6302322144247012275083208700954198890071009907895858272597,6302322144247012275083208700954190425376663316646489135446,6302322144247012275083208700954190425671811221825841961303,6302322144247012275083208700983915495642957107639310784856,6302322144247012275083208700954190421243619851220994464089,6302322144247012275083208700954190424491219601108430657882,6302322144247012275083208700954190421243980154586227186011,51629113434178348051395414224503499581608120529822156364093790,6302322144247012275083208701073047178471504487432047728991,51628966314606424926065011823188893151925607687150888679807328,51629064394321040342951946757398630771713949582265067135998305,6302322144247012275083208700954190421243709938608584956258,51628623005671524557481645678216727977983809905728959867001187,6302322144247012275083208700954190421243619851220995152228,30255578934535570725221,34682797512225863113062,4863988760683452777,4863953572553267564,4863988756925356399,769322778442371267581644838120084283677890211413924210,32470161148247404026228,422944693235306359752474593218261189217225590136476439059275094391,1198451700629332496592531134843,2505892906980683546669371758972,2505885652097600298778958633341,4169536812676645655879899421054,276876482852898319552911743,295012731564541987458783616,19797969280834683930549271726266753,51628524925950331847959826285363368107046537838173453089675650,51628377710591225233644214996158773165247202353682560432118150,24795342688717003561356,98525485456,6302310171625420832586843048442860166581635282487951661457,249922448552422044946299815446302202258,422945496459108248794452601090867423716631944914118300664161114516,285340734711818994744170901,51628377770457621078815406630898878751822695833629647858735511,2416735833167861145145346496920,253900692949087332160215449,232516414446687964351087908269433932201289854550573166776767932917314112362909,2525695107773648276458404780446,2416739461273719756116578146719,162184964378319168934655794120283396515,26043881732822558899625518589286820,20447046011897116604632826269276582,308312981777792936201656743,270825064199759061132024233,504140958497269177328212394,183777976401605026627983787,51628794684087141151005772478970814449795180295474798990367149,37192960029468036307375,167502525477800362327216208234809530802,25962752021863400147115333083208115,295011698492852656843921845,3644748160043960782833118091702,34683139858365310704056,302267467019816075650636218,1377629194593401295419422526826369738512830,696973397598874853089400212353379520747967,3723878398533872701730917554624,279812878904908069674180437794372590019,85080896313483610685307660605618067909,2416739461273719753907621894600,1881891329073773311748234582474,308312391481982578569746891,1904778990938429137225693156034528477680453788468684743379754528022716127588555213,2436525944407211570107343935950,264782796933714012697237968,308303831273901288814614993,34978161647371867462098,295012731564508993519983059,28383351377824835179982517836398021184212148232361364487090998777709238741,85080896313483610685307660605617281496,85080896313483610685307660606423374297,411048357058066173695498715,111000923499641242429787873378697648604,28337333651061303843293,232516304018739833683788951700577807478185091446865398599318966116023952382433,696981374102783355927101626065837685742050,17850659869129268600298579256678883,218840368692951995351570917,257527913490109977001728487,304675872664733015638186473,101209119210,67134046473138351511050577483606923756,2047364697973484414159784232609026472024558,3723869935315049452601081600495,3763492480676610673863373527536,28883300214535773545715035251448305,28883389355890008650011861386041842,102285613555,2238416850724273468736130882036,3723878398533656513547049146869,24339961177118137820708011818654199,71783180135054858235495241966531975675,3842681951956134581177951197692,3763492480381300674281539541503]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 939404144484534659475189431844032831031565742870727061959150071635612669178069579396568979452664673417887467257477030445377516709219798708278067065150225358317932548374428362242984792627223964834000770403226992168871798569584592984860333050894691118943130366065543721890953210839232001455292276208059562586548699192164042628986045096328497273171262390840061131837003302797453250177140150516238535995210274115181879228178576587681825817897093835364709814200615720452544067460476896310622791509806736275566344030960550909219609771815005573217902515008215147795329714610514214981583848922829511931085302406750522313718568586414249589927464867047032595205812138868511410741117012034876725249042364820733663329963790720669150581488138447101256566170913691817299213967990538718809806116112218341671366340383737993964632631692141794731877945422341973515721360698652803833722074975608274947098239235687260858171439470096643679206968247578228799396629424242683944290803571763148851188488762320096912699857238278202621584461981285026994954707729706018242653767471747799535881421517094915610291670725902481772938703924086005274494608919113801188735533948149441338467361288189550242240122886122535007227420639032588818654367901840103800374377697957477825560307200279783373804082520940438839100670854772157945435116422018215507630661784942258222196287043880836097222221179960170013150966431314793975924217642901385328295103419016084065704723410350184840446464007033750820205872307440336127533899622378063643794997762128900465787737578181387015163304808598868091391499391742237634113213962081614505192834972102085383162764327121163399789318238681236673600478600868761645393177857133958634397714669294905500078572184084819624632570147968060474320080715084161114835055320514620187119265722776523799229548778716629205184188602188517367892373686704587123650729221844812760776857174277889995147350367875188279395614333736779997150982823652298395971677909168354811256818475636644672510752129910763827055707743748616355620869791418169032517915002164887052736796639599087068766894739848182964727049179357836980243104040472177017280211803694198615359824755655600044504623422303717471466693220702729571948102730142745084791131596795418523629589588788443285189076551332219163522718250038619069457406094316660271445014055102529556144165189508163186252843096524346215267036056727909414525336077153142035085724945387696189820615475578730269700207080882483081946099314304608492600172838324717721859723501548775571153058088512241507769216798597383030663982065565873948998450849821454189117271776686101868198276150197863270127081959878703759634333748128817182687916831438052102820990238345258099835673278025721885725143703156863438978784138287551520346855867974608077028914754243045056611959167777607960371841303043021748087130528663089543025554297575548712112562135084468398851963650623961528255824008252413657267500066682332988384832925376970576664224870525333228149664666409127323668530273200375050345885877526719149324515115090948668965887676669411362376084205197529679370523128874227370612158888723275916034354829963128062261335079215273459482945757856641425086033432494184033874444757580699592056424378029089045717906314508577746058388207704916975428558700681683046867274987438809259965194418953503897961849106980463046057428528873475068118674342194210811623007697207961578078455583009794383281075960098791481552101028932208343368547184165308438061255570554293337062012704386843529772210644767162579345123625842570401331640892146547891474653424822168539300793534651661645645475951349673408908659085557088486726245921585159160645502819405578379858024802328582669894226462462457111885355270112017987449630112027638420382265118250202406771799324247313533528144786591613294749131596899273760274621038658226123170844368837671329190615926676814518839300106800766657337363536)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [29856974723800044570495395517995520,244588337076039802588686110220977740289,279289906678997778231400963,680636517184281176642360187802761217317381,6302292212328238187775088051026900976236171605589471173126,392916535835196397548018183,769322778442371271570221350532594095404908576800938509,297423793973217209137469967,36306615475246240864785,27585225980556892053241344731945490,10304672454428764718536550725425683,305890702469599640033040916,3109852882245806566348700850709,307100218566825491315857943,3109858921414632362678089488920,2268127411667122595333709863449,31560479239759029987970100188420635,357857391305911442713319965,10223433859156517706547049635322399,1125473186273193690495435806302118689965776031868656163,696981374021574484514277365536343177828900,25962752021863400093065538874382885,3733781917667456045622029195814,6302292212328104263518520968093066660558041916633024731687,37045314008291889781289,295012731672674566862412330,32911838036754411625003,2416724951802412882353000192556,2337507670653596706381431478830,295010370201160965587343919,1350403942564537833399225782042702287706674,37487080986365644446260,422944291231055125896732035131257116481547221883161028398964709942,3464721783543761510023724440079777035665401788480398138094169433217593,28383162633512784452453941294485761958854545303588232948097575158625507899,769331183504126181747455891303884180672518872804792893,34831632655242214119999,25962752096817538851017280992877121,28383081740505330891263760867420596958876867749965761851201546226293447234,51628524925956544211227510560986621800202417650562808822536771,191033302206723878061644356,230931840426270136929819206,28383297429953905176303587600056789266823287495732897119619969589974571592,28189921929233952086601,914746799889189085788320324952080806713930,295010370201167567220513355,19797899952564673418709661704133199,276876482834883922386098770,696978715322273238481558189741706977778260,3109856503562993133419739552341,2476149701350653376225279810134,168822178809387606603971444087015479896,28383162633512784452453941295422442267823202656866758344867424649686194779,295009779833293012843764316,3763492480381156550297638574685,7356864646146765486852375785961847528991180199388343573089,2416720116099134423836301367906,259947093583189105867266660,2476177510334664067738701994597,2436561009897618968197820127846,3836152894397205858900489783390719197829012071,28383351356429258148262635467384953622497662421832751163874573707745073768,2218654543006877775699351738986,461828554846816746537982572,696981373615817302942164531988236096936559,3109856503120091105275994413680,380830377250577804051323506,34481304692310739782954165007096436,29856964820279730287453196325001846,24339961175909212001093382643948151,301058541308287839143500409,28883300220580402643788181124979322,36602375944750834129532,34093618750726335109758,305895130084535885419649664,6302292200999905456695942062808380232382302444514513951361,461828407020607583086942852,6302292212328104366970343255083005515684554558695561140869,168167626293139806569753700024512584326,168167626213903181131345639724951935624,388084079850297963568536201,3773395991840137655824617052810,85080734004727866412416634278225386123,696981372966780223431342817348940668377741,80427868191265314913304215336900893330,51628377710591224966002601518071482793188642194703311134661267,3423140386208717461,304682365954746121257392791,51629088914249694331027152342971419164612298865267352326806169,3763488853161210035830299433627,20284846164660239733233553696692892,257529537037775644066323102,2416735832577565334785567103647,3464762926983458044621898055640444692463337554748640088082824490818212,25962742176372263129399068762053286,10323273131373531958878941419881065943535282471914682129069,51628990855490454899409951884750139462151615837864194857147055,261155133526676654541413041,222466703393909317098969779,23203690676168195185877944975694517,493260478438632557954407095,34241282748907394603705,4327282089772413536474130110647077138121460557721512021107897733946047,696982703330798934589699265315005591984832,276870726549892051369925314,67798741600669224645452894423341996740,3763492480676610709049088318149,3723877189608053051911195859655,24339485793635942417321298967960264,24339485792427016597706669793254089,3525804365175551058874964515532,30506011840789780536712614946052814,36602447894566155885265,2357317124706043034587751717586,275661653210269060995619540,275659882106665202764094166,85080895838114635599865756829499792088,33059375960523979922139,80427462424200768616662332784906345181,577178715886279451109385750502753301633759,270830820106540948193811169,83086161844304760256977487909752543974,19797493857452180447155474391046890,3763491271455481086042254514948,6302292200999905407695280739405494186484952328358010985275,631635859755516942799583184777927449516862,36749337333015270103871,696981374102783336583550101968689448753984,28558900518836120726619945607928641,25962752060549764298615998326020931,1399397295243344391407364573005021997210443,305895129976429699126926232,51628377794402863904861257584044332587350924640512306805382123,3464769509403446360442025726489730253425518047099505462399978874248191]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 746815213046953241999326202839875004079304086841114110188943942132274520187236920371000718942753243180494140492135638221998818727986365100373437162790941704477419572528955089645892294304587738364328851935653536322051586015602899262890674164471615113811409424757631415702328023837000357603208136114709549897995205638912708327829233470539927352662815435446061360371413715446328174026169624345208831740795071026617372226002157965534584847731462570194087957889118732312185796435356896596188118182143214189905783868325814382138276556967008812397938954710476832472950203320212982641046664695169216245946354094219648211982862153072962252187241182163361412294430857001309278044076788035485158331331515459883805301451078346771755889348591127934224992394383847683722352181681647580873091936330708336526184335365207234337813565673762584018865072371376699658045508954217853214984423683349657291798245524413855057748964637072018990923706959133141984270075882461771858172926106033105166182331897918892944741139167336171707880647025199508996355584090316348419772284380598813031390131717981929119767490615006772106035574415419961234467840169099511097667000097279148568876915169360667951061041207126927246193209957467484506389860021478475667893118303624304061185956639555219807221930393723973723743171128241451558697559954786248886329230191340146847521576342832352744011558466395368883824835804930342705475622586748113471539171780886532220742321655245614071303059135707600558991225379794262378644378709823060902227131776827633282639229248147456176698281847700519307447777705131922265574598036806065487641489697783123605229013080843060315890205666517801523822826433409858726902674441389757365325066048256600139186058386357202555473279406788967637528880139317364148613654004002380851286740818888011095298916493050507958686900319689585390280386820550381075728356182648889776897389046434872118643135527780956834722016028021390312890204146532264085903630774760967137922360747572614314538534194802458074792400430115600093138373468203097054105349486445954132801053053810180707692754160899837908630952927161599837243677530115200040549618670342611906702143886183216594701201120612977817839692787627658601266857799522118418299695170371907394954289655172856278669490696253604607927115707215079942992771070624694534725802145137574188347255855731144302520895230716987567108599235006606590446029219773385510004845647112049166362308784171535431895530098295896852514651851861225658019263333825524345624577885461948559875028440348569250777025214291948253377607330951909795892131598007199029051599425514372020791582115035682769454472266326841162359611715557012965843932355666660660441671812024707843356536925478887333074679712163904935239431987770463652460647868333228157681639411882759981829906656998738271806924575422932323999273625240782336467682123411476313504266406345875536746749905383816443616190491038042373451660786177447387126692267794053417943893763165553117617955861641580481520032771373354699790616508724777782366147962759553797884545660471693358822031445770947849017546494570934576385008790804866508758836393886773753604502189626180974749576416593021986885617105289546393362943970754044417258887533963617539676169312692861395837300523808433702455946778118391579281677488947282617246118901822334157386260223176644134528622344454798051046)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [769322778442371265587802824634459739344859876021410862,51628377710591224966002601518801768383584530243593179252562992,217632328424945755207801906,305885979526585640750292019,6302292200999905391357739443123957881246393302781363362868,276876482852898334854224949,2416735833167915194939288624182,4288379048182855850182652730423,305895130138592277502958648,28383337896203787335876080303258516083927750865143899843864706899154213947,51628598503703995521280175900637660687918170590857170605481020,37635789863667294772288,270830670784978366701149249,3464721781534794688614453787002544425987119675292604253354779037047875,34536394557122156010564,36306507388855183973446,25962742157029450015565003040398407,297428369414349415783275593,3367452007324409046482048130122,23041728506159402168703226862935116,479958309151519384916859981,28558890586300848794977315641629774,2476149696628070683185024572496,275661651120449283133971537,422940876316056605535833302083430612645128164538719183343696911442,422945697718706586699875418258736051871896326977747738208316595284,25962742176372263129407868882033750,2357267556533595338971657313367,388084079850313365321620569,51629088923230987401666577281600027309153416696292682279328859,34979170576848733150300,470287197346133581006707805,37487819466748268158047,14273696626680864022214074144763139791184993379,212694653909724356204681992428796255332,37487819605291029797991,1904774467699542336124667553991319273740587865865988104752590699655761112587476073,25680714304861597834347,302267762492004611255802988,5040545601560716992998840440027482803316923501,615300976753017211059428764651775691267182,305893063778893483495562352,85080490189924980418096507144166087793,232516966478544401793036256047609569212689079088406021213268047406043571330165,295005647204103770776640630,295010370201167567222086775,422939670842708403800781141522724929430518283251774835212762389625,14317775400159909676605814007872054599678237824,36749301299813494135938,257528356446190115056557187,357850307612056555664678021,10385831803406085208803622436248710,3723878398533872664338930375816,658863766021046400477284489219673850256522,67797524626382444011397843746247810188,3367337155682124784364033809550,22717170344465970757331703403486352,232138552600624301496736915,24015373314535170207209913720806592,232516304045719528816181664860906722452019521390837072679625594489679790906562,297422908529501671079779523,3723878398533818623342425709849,383169562539881979214369774700025911154196340841586053,2971226561680780267947893595597,51629113404242043478784095874133631784713773432395925328141781,3179184781248305345582339825111,51629113404242043478811328432940664163903710224630785903074780,478752777568851908727479774,3723878398533602450560311926239,116933333724597178116238984825139495062121455853025,51629113404242043478789550361457724102242054249755152737541606,2069166696128345225447508863867476994956775,307104349142302925967629806,10714357139867567175733502245695375115192944018340345724136658303650298227932765896997465386032639]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 62559085508237806825424152939087938532456380961959629358459127519275069847312290498972973295815741036768822587105479796032330995718703736604924318811108792498805286963208986929996880637821059977911011789461779518663490741311911851748934382076150716938399415125369825535715187372367314049908703835146535829551010249054325980680959759285067653531778041685349711526909821626282678263379828695373838285682509296768131628814709177605244825933601386758940454554510063289405402843318819076259106530715167171001212861569138397936432302890925020527917700866449097707265379575637069015912797082030202392787099005291651086949623858125175767708262273573669430505458738916464961696228036594181880098137633659421530282404486092736621403081725557671252655290124950634131658750788978886424649592787636289047473447261120239246301787353504636958323635024162312760594542602366134656515539387022722879773534097910701829538239186546678243631042712810100143886803240509176490097358764373538641744374303047938173031154767806213895110637174734828577116840216861087602146186477343504658446700297650372983011016476512829472119554521252408606548962829426187101858608102483756493536233766927617830178625337185004087478828251981272080924998186915652858310973569727955679254872629709138502062227520412549124595840106868732853943770451877111868184568362297263897148954892641394665497653284637649012645881368868676302836651818490356420089297712037862216325085230157656537397815026547914570502813786314517800522505181547364412670209032482231629306698245880729871962213241788893320090262988016346417659987365375274116564044720042330064711119416979694171824692362392304403981436056922306503613948453488163824278646144188064230744062046372392384825030764762659383499725385346939747204137458871075927077327246960352442670298532499284661473315508073489821536754162518425367287860644655257676032253361275721385756574693025295058424760458994973117945185874933659364254326090715501417316169071075958415575434707999737991097015730503923377463383510688282946910790491903028422366197795334348849520985534325292747513844737566258181464901046340828248087761262689336057552100701304266785608009123965030258031897999024927322857890859581582548622496995647173986949466003851509002215791864039407668531119483142546342506459392192562086461112517680066447236458809110488421188625174268487946471896350501656437386988269144612944983059500678304257444318435197992065469814630778040582878515036586916098296611501468260369948295568283425404626321015260030767990433135974572548308870306305447860596005901244781217410281751510665160023676499824226395708387514252443498847702686779056064254618396650000507137011680204045969077903360334241523755437374580040117205893215367618711929773217230529919959383156044630323302377085213599471384776331176458521552035207644431086828171213298864101903270219987421049137168881190575161488135304176749111315885550360955297577426317759088783842813687387420977549430067666669964161880565416776200140124956451001517246792177804390047365382286503280236749253107294275326920063662015509053700)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6302382007353765073093761703296310532459731824178495921711,217629079942488143663767089,3169263123504034417097611058739,2139403405589468602703200951860,33060384775652712029755,30831481242416236046875731857120828,28383337892913380823006263344091996753687362278620186020938203840501947966,1260165177169609706096111527340017896493736958324055616,13630789516704225927292148277976642,3644650234838800546445638770244,4090301392622498481252409876040,30506011840789780536712614140747337,34481304688683962324103680413310540,28189921856644709293646,3208861485036234814373688155743,34156845574283226997105035301396067,10142324010852117916111627854061377,186096463075730926634090414880080928581,22717170371062338806867943756504913,24339961188000683932649102191533919,196735561181581219042491285537764319073,769333011451739296627481321668502334467147912025907122,33797822254624552361908,276871759909884328860098485,297422760865415492850130870,299847400960540079474614200,20284826335851861729320266833141689,33507352825232333363208535753203642,25475914764209097524518883861438396,37487243005998113791934,5709682301696517132684382637595283649372757956,37192960029470452228038,35422018535405181607880,37192671700111676973006,299846662153929443692814287,36602375751210209681360,6302340108660030480811338950218066613089194894420644110289,37193104116061560676309,37488324131611509563357,93911471977828524280360694304970054871728730316767,4594082886394814432,3927605124642086881,6302319153284179157111501284146079101980393242823163813859,33649113238778796220388,51628377710591225545854647775587566491941197535879069347258343,37340443892473248227304,769326068248444532224177083568250167891490225264173034,31436639006588096061421,37340461887071689809902,51628377710591224966002601518071552120251498693120082241298415,47815762257045511872496,37634745028553745965041,459410703171512495842435058,276876482798848542256013299,51628941800665908922940922256422198718849392347362494288142324,276871021877967608932835317,459410555597559907776634870,308312390563164690628419575,513811036672437910421020664,454574999820965605759787001,1267801733813949090692437680122,2436495720228649453464509325307,3109852876490368361153159929852,3525804362961725590651708678141,2268179400643084937144448983038,4209143639198070324804252409855]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 10214985115526884609079947231658024146848406155649238206926951211786224131859187902217682696857735359649377077853452248758630658559983636573616226159420131100385149076846227246585459797430343446111929388169313061753849575828969198692393367197045648764543351221838212636480751697245023414482120459449008930695187741842875991956796000523049651152473010218501378180422897137821366863929757592960607296741886133297901359211431506851419866252338565165806842914054053471642698514053321811576671958922603742363222247070881117410361244145773762830601310176336430298195849835847407862743283978863465871001131668201895606845005209114446179084515443630531159074598967443995123459957398679242618216219341393770417929142358366374176122382508054639899397818579138212804640570846968480522503512708808024100351944323805422431615487027669064645151275313639818016019731326321921270216150516895164628091429514982818412835132769773636786804327315183494430797679193620120646554158744668201530816799222455543318090857515922168423815594491062645409662193066698109990373260983393745629849856725620072294163949914408375991121408476620462062218379635548884709689812103919425637018258607588322194249393508785278310517938298617661286818672959525952978519579379891995687772103888850961516453172135618297093759494986927383045863366521680858674059094503275200106980060267369378159850738319300544203573677400370952919600177098014468814788070563864239882298597906823368898061334968950430048123610497239093486552169142472822481584842724653389066674928541302113184621810685061803929195968735706520300748487516685677658781729919775822258522808034810974160371277963658795777393050298310760477862424019720101728513529369107990942001075701139090954263021961260131324000021438690475023961547017018681680505963399259750085942201194122931210806305964102215649846274394871028519444137366230256329420834487237544193114983146079216215295058031496751843589425751220738402321647668665126112166931581972949506360623654318745133635769597687242450668253466061868411759593313765563315019021695615058377672438222516709418824496543229465177832245151062922047304018161855934738306917211932464571675344852026093078082421533856843791353826101182681249937003626782797216003459425656785642477822899635918114262133720704312635600164968387622964626429672239144928640272318937304619652172488631225907727161715435402544980991898675356788739409262612617823484228932541549370709382685670828647122783695096826839904336087562469372363154102149503543175016397548605939999763022558262343583010581668273769530633362962250938104163017946560047174883319542338652693662604961967416137400085015112337948875657411868945682895266428750813430605996695231958472955181712096769706915189030995256887905318262375694265622502784412564973342289409195894202220447745287992916101513066537371823601021878395357719005960493588940687785581754040639853991258113327770204329598992785912934514198226788306001206815256139416663288454062179237672768111353779608741733831533848762517992751955489585445393657195997588612807992178486049084755892777689144968818938134992289634702973376775524844741832715305239272)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3525793483957514632296224038912,3367348035571725408464978878466,3783298311641415384663353434115,3723878398533908750318340186117,1267792054142494204109090365448,4090256657200985369275139727370,4090256657200985375872209494029,10304553583165017636569135665094670,20528274684314353165447461222391823,23041778053986333224013949181927440,28383337873165919941724498239526668348440786425252479676027730995543711761,29856964834787577992600490628915218,20608176124192823071773857920720915,85080896363065285472934564519535353876,85080409535713575534448336886492700693,249923746626636680276808676727407648790,85080409535713576568276696927619391511,85080734083947566003203784101304639512,80427868191265308566993721445680717849,85080734083962073113039159651401113626,83085512698250258351621328679371317275,3464762926782688883773935583893861826651336775530260832988148144709660,70456386216586847059251190246918004765,80427705813114802182217774076443369502,83085512351595613066579389929799950367,2047375332365407684828060050250197219024928,305890702577699229794443302,37045548195469024043048,37339633152170874708011,2773168248785530329362929557548,5709671416650406791040807536877792238129651762,51629088923230987401666577281600027309159615685006975653290036,29856974723800044516414816594993205,51629088884306447402603848264364724756519846080029358973952054,4090308651047897095822405214263,3179184782133857213492353769533,691534862065506381993547226121776928301119,307103759981406268281626690,696982703574088819461061451322748981092421,51628500415009914044648506990596688502167818099944026185048134,37340497948865331535943,430393531643407235837730889,19797890041790804217986280237178956,28383270470007238369005657657328761282845136571760212721925092013797449812,3464769505385954118249274748509122724010620686265195136431257462153302,2525695107773648283055474548824,3783299521305050719057461846106,217629670238307300341850203,28383418759587939672001496099561714991782523434422876743428317491221667932,285340734711847580704874589,299849025319003227543576670,3464748112821882182514641983087762464780845135608502200201772663218281,3763488852275622205095306240106,1101550599175946048341196394358428996023211274939146349,23041778062448813961316353404706926,3763488851832612035582506213488,3763492480381246611295070232689,3763488851832612105955277447282,232140322929408911361876083,2436525943521749829174854393972,276871169560024181851693173,24339485790008722218605243905122422,3464762924773967288592891012266619514397566969028715240145922842599544,295005647258153567937765497,37634727007558166061180,37488251812312496775294,33650104048291151487103,299840169602456078488576144,37488252021223999971477,3179155757435102593695609921687,422939670205163317114013409249862709200546405580815195568524927130,34481364113432920647118142201962652,3179184780067605682460779094173,275663424097700137112969376,307100808070002313457344674,37487243104964090765481,25680894418060366618795,270825949751560991858008237,23319422911065019687087,307100806844889060970700976,696967412583903371714232239643079863738548,308312981777786339131891893,291385954105731089848115384,1372180684819442497272825114518492808093881,2971186667866800910915966476476,85080734143406172115689785660422922431,85080896432393562271902303833058975938,461842574390338157274931395,3464762926782664366838438019568005308627336964218211770668157649723589,213351478877943934578174558548930470093,301050276284162521898819790,3179104981370069146353374011600,3464772798604976382410400063801927726140694351089692844574208987406547,2525699947904541684425098731732,3842681952546502449131768651989,19960099764746243782605984515334358,380830377106427428381630679,4248721444857789279455200813272,3723878398533368230394339827929,3763488853161210035821708484826,10304662541231287809791210826834141,330055640400696184965701889,11463802731668520921364230652580678568658706711,422944692891991436348344159761231028125260769944760375368454938907,232516304045709653981007917896597262607785460068511633214909470533572692975902,20284846164652564932834603175616801,232513542619161862134478362063292125709610968042948745925390515937476759134499,28558900518836120726630940724338981,51629088914249694331027152342971538021369526659816175789580583,461828554846766162560098601,3486193907448908450652113346859,6228744399353062282759383116267152884841067822706221654316,788460422152857674932740311292101074971726177025987792581566680457737610847868414599293934611457179263281,253902021709162212166836530,36601366995458328404279,217627899927345770741670200,275668145617477685215928633,36602375751210209681722,301050571432061099081244987,301049538324314381729177916,29856974723800339592247008747102526,284129004662733820374688064,658863766750985332600962139141530840899912,29856974723799454220641849069543754,3723878398533872686337485447500,3644650234838854613822638235983,3109815400085126236027799544144,3109815400085126236027799642449,310731276337042729928237394,3119687488328099291270843736403,3464762924773918233766152738859888510530209976966874066371400883937621,24015403058946036005546125238116695,232513542619161862134478362070600169184941609301667896704787679379603119612250,34683914569881133916507,673062992322083862466348365571783852050459935255074737127464051038,1812555803146926324958976581983,3783299521305122741461758976353,295010370147117773816504685,19797969280835569518417393872937327,187009140609789564987623694764329151252671407372886826185942829746261750277180748382478705,25962128096456822802554302876918131,270822703088643395168543092,305892768649057673128714613,422945697718697605406804778833797423263751785859916712878364074359,422945496728842429763749227419868118446401735009599644716513010040,232516304045696488337415129602666138496623025799835225672904306093766999449978,3723878398533530359980925165947,3109849250008075445639591141756,128627310138254399668458335252754284172585120604541,2080014525801965701904715870424972638724480,1257893375287558382342231794050,84415795567535306647334745246839349637,1339503611224640976504080513083081382502791,3783299521305104727055732285833,2436495720228649482054496199050,2456268905473147156973986554252,1350402613336522241442871705946644933288343,28383000808003156998837690682267881970646179685067557467796708805402829208,78947133716423897191390241534529313297217318765489869574775193,78143664694294402053619260488358731995956217268598473157124506,80554071760682887466932203626870475899739521759272662410076571,81960142549409503958031420457669458688345272524302245873230236,79549735483021018544718477319157714784561968033628056620278173,80554071760682887466932203626870941411138344904742302142341534,78143664694294402053619260488359197507355040414068112889389471,78947133716423897191390241534529778808616141910959509307040160,82161009804941877742474165719211638502261724753055455245377953,79750602738553392329161222580699894598478420262381265992425890,25560142364285884263258776358756846807642900539792666630614615800477279100559065031076,28383000808003156998837690682446309710306232128815163296679554486636781989,2608796699880878412364341628679698521574784549493441959745766534433609340397232550,28383000808003156998837690682446375052496860408289693744839689183986655655,9710661069704714177822079750972788144389993840617729728936,28383000808003156998837690682267876529451865846099146975785394971286315433,28383000808003156998837695067263535597585831460927333877515049940503699882,177062675881593832144516049798982131200896036771296972059733965097032366501321250024071595,1904750941136173974605646742070383964594628397091454824571576506672300603557945772,295009779797226828402893230,165508845783010271029999256279255359920,232513542619161862134478403977333679260445404858833690899175876329429990056370,56377825827973983314355,22717259500327315715018478680940980,24015492194255641885658020816921013,1198462580961709028253224444343,25962752060549764244564007510254009,3367337155829698736953710191035,232513542619161862134478362069138489103524863430124030442866858290713186214333,233954512812614967934271099628589654462,18093989320935847619412965905244607,28558900526089675608296524681814466,5709682301696517112872505862614483629014393284,32765309057824266592710,65288160340222479849283563749629431175778593318336130474713543,28383000808003156998837695798014365144097339460306847033590805215456731596,696973396706349789276969820066295390446031,85080896283817785163665322033730822608,23319494968659057615314,2466273990020326920764349260243,232513542619161862134478403980987522622090329830704143135657292317713504608724,664292329748109851069134687919590429303253,232516745811412199367543541203037260196132982599727455312373981850763710079446,411052931922660649335398871,664292329748109851069134687923989281120728,1822468994720084232015351914970,4040782583748739252703300100572,28558900518836120564490359022723550,26043881727983313431868122499686882,162184315222353895374032518914072781283,513810151120622790387409380,20642761730839507552493888406815551482095789759688107104483905323322490916071618585063,22433835009961551110632,257528946742000473761554921,3763492480381300654490329719274,2337507670653596743769121792491,31436566948994058133999,3464762924773918233766151802179579541872856698441477296521909823250929,29856974723800044570495393638949362,9024387426292149115675112204876121785485342576423749034484,374784271350003903954625014,696981374102753636903678039636835883819511,308312833789489383155114488,579274657343784501690655370805927760746330578144090486994442527227,12282972604449131225074222501845691275245630242727279980483759757234516310477817907248638483177983]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1420847983959618600424230180914843313416571458863091187101821726430720444159243259548720521337029377008755792922301586869039135462580824799559229237841708388862385482215918555822695567988594796168245644827510434244427237378121583673227173613673205394869676435680633387986178954134209998825300131949421747718551365867236691793747923422866966017965787042776385737868551662695393423436238713439192600091559913107798513231714962778657104408170010016102034308420543573915435195977174082537611515418324796373371926843185370825198044021134980384242489782323437075867137251672031635992150597286817333965890317896133973897885697092687475786728524637242204821363091919097324578643424204479152243915190899814400868237375011490453421523894010833710887367458464764510764982947367046866211289068731564802052959548785088809875491902821250084649923334742536931151843200181913441221952725998506173108244186275417583989280872348697588814346833335876314677266092203967056810397128602429348123376457053862372123876558185953641936527057332684225450212374049651280076065612820643168988553144681569109014218275140975977414481537607535043158457797008555463530628655295476154382948799104416439071778351264525731072591346579960890289110587875403490889704441427612968260650303853220401994695677616100414050493820778150460347391217189174634266790191818272848338556538453553458178932716645206122328396396659968007452888149149046320468794318115850446068118442373752268961356839173043074685783975905133510791944493297487953157428725989402528236805214905325573316849697522460453419676087396319261488152339888889335885540330509611357354513078119948590398356108409130121133230053437501877415023236210195644079337734220303043120568809690817101568346331558177189958932581952240864719762395784790566314667767971838212483055237504374992383187457398848999514415574962242113146445773311092052788701495266068254065302887777415775121901512441308573266984141563845580760238030235513379053363305949433420216071770372967030668712338053838815889485282072674338775373368162944336861377333428237173492854066421847506031569974330428472170553330439697283525982336966337252414913022318717277289196312266770772531587492789573605906448209422425584556116078695149534346281193485252561588396212202643194036803865989425010598928183223026776919500953964632005977722353133719717333957172181802563375722700288767746157144551716550559126935284318456783299099084665668024074976405204573804022133451202236272122689448363655409206822377557111019887980765513003701812881703142239794521733347765298767445365679391818528811739333058731029122900551603481500403878351710445533039040523656511686870348128931783652421701343562791879242619197169844882981340044958402598916488094082214214922304079364123388349896668453572425290809614271649501185917622883225860290911944529848025674869007996132277008319286674841777870708053925467593522442394318718462174812967532611897117952117585980306323754379562258808723936645442797777744358074760402641395431407220572558550437607058048111963591300504332444614089806140094216182774265265685170632703329889678801048427245264642623026628635955949520270015417346588188970630094870489636429612111726315161108873418055098986298824727118982883570641757782191076906943623392555700363786027914483615782156743696947058625770826033120583199530409225224914373742659376502295675970597649387883384409953317580162866321787196449526316827791426029747742334074248727734950926067400801999333271613818329577550090254156743034729971964864646662462931249398776470197993928302567794256996432807812371191778307936745286089854817806315822590064189028559038953315509548621218980616840863495874571852743086171541308495415148364910096341582611480889009021685334350180833027632757850276596515189340194867686186530593387300087155272661771808284389284914045189156499515882)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29856945013239101721368796059968000,308312833789489389597860354,37635645818847963881990,256317068218148217649930763,37193103907133142901261,22717774497895048345574445624795662,3763492480381408787072150282767,22717170333583424789534391629160976,696967412583883564673603673563082477543954,4169488446050004713983294710291,24096770406034376672897843399369239,3773381491076774974134491947544,270825949715664147240854042,475120244689819433395429915,217631442692999842339889695,304674101705382887438459425,422945898267164122033466712755650054946081909279317197429063197225,4169533181028651826599611376171,244598073632957093009733976497927463470,24015492136224988880823779756384817,3525793483219698919139366249011,3464741532411204035958109586489534218803063900139519332941780934369847,36749301304219057398328,33507798559818101282137911009288762,299836627539363550102168124,299838398498852220257051197,307103759549054094099128895,3367452019278331567207791338054,307091953344616543834382920,275659882034579010687377994,20122260003954167528436735651095116,301050276284162521898295888,297422908529473087269970513,31436548934595548848723,30992789678531565876379096182628950,256314706512447442462745175,6228816243121226863909629223116287410403103902066188362334,270825949499359412725260895,252571494337902819915676777259990655585,37486918606071883735657,769330818128673286896017415783377847725244182403916396,270830672082056849415774829,2456276161389500435099696276078,304685907909820437703205488,51628377710591224966018939060179090431455773503074457548661361,33650104057087244509810,28383337887976867151036647213569389461884802856459137572241093527462126208,307089590593983898610049666,769330818128673287561848477119689345610737041045627524,15173064852528383440886769256276620,3464749760737459664117815499106428051726170115079948997732494095065741,257528356446190115055903381,297423793973223808626893462,20122586822542685313593388487680664,422939670205163314921493311642024086667655161684620490274921423513,459410260377588336681722526,256315297474860923352916639,31436512846421143691936,17282514685516333725197937416348321,232140323704228159728263845,37340155633507915408038,299841940706286436114637479,36601799376230281945768,34831578539479455081129,151133585719689195734475434,308307963849053923833488043,499298908349729660140626604,259946208121448173377921709,51628990831541923382366230439522247526773828766208178936783534,461828407164722774384026287,285340291827831633759871664,422944692965566190645282202414499455795026452298535037239083573937,425564321925098646422987442,422940876193427030346717539660042633958623833260013963662799053491,1257880076069948437562737533620,1257898212318317783456016442039,2931588309728621241824291496633,422945697007493946937439737949419560298108851102065456038251242170,10385802025136883935279261779665595,10385792179652536075982462998848188,9817805478960702433045069677339325,10385831759876785952599403114963646,9817855003816565987181850761929407,422944692892006404682738293535528520939555066548460473788329796288,10304702158946406058651975116923585,10142413171556249846133802480870082,28383000808003156998837690681554214564161495122430266836595521965023961795,20203696703488673520364641367892676,28383000808003156998837690682267881970645124930435062309920270787440583365,22798626846204369433636498041348806,85080896432375420562882314982115386055,1372160081785507831076795105509058462753480,253908023169185266345754480522927448777,83086648671663730686843616574586757834,28383337879747938171012315563455115607022442222201102763098195826757247691,28383000808003156998837695067620369287534392643427535494344369777875821262,680645826567266807663659079811692598665935,2519868375346619574279039112151118014045356989670361325777823109348085056848208592,51628990840523947605384737714898886511906495422624321903174354,10385623761771669292130675460711126,9817835193142076304396682053722840,1350402613336522241440953136410597252539097,9168609895973645505203130618913499,167498143912745515773386259785508856540,760343313274558309649307738268839252742669248110797533,2466237717670549623838492697311,81853548186593037870064481060550849173017295069920,1047161832409716683615497141853548356250294732618661053236505528587064078766530516543690154727,308311063262366074879845097,307095495623888467509519087,76734430544409790058003468433990717315016251138179983305024244,547813570088457735976228208644009279659457167584305921,4468072241212072707,270822407310218864888685316,301058835699517911549027079,232516304045719526606617334076141239360087910869304089264658578212384704733961,2476177510334555939558418129674,33060384707480843723531,308312391463996776758846220,169496691514600754814918196137551340301,2060145019782103906996329915155,14273424384836591322024313708173360989513720600,270824178756111697895531290,264781763735840319162917661,422941679662419220615037737118609283470012161801737245495534199582,165504464217977189421666173633299096351,28383000808003156998837690682446375057149482991324765755535923328464397088,29856974740725743986942751649833761,2314039737265937912907656543810108509168418,22717170368644487167647482842391331,3109852884902137712962876285732,696978714916565619242009948898823781753639,9024387426292149115675112204876121785485072290073067561769,696982702600533162113296851814684260573995,28383337896203787335876090168483771041669701057198165006903415135171683117,51628770170146624880196517280133169560340893140182853790114606,20446778557612594255219891671802672,17769500489930573759258854502376242,3723878398533872721526152504116,232138550943073136545276748,307100955878227854523048782,28383337873165919941724498239526668357081092916412926979907718560085353295,180784176036588914836150370941794526033,22068380863840977474162800867189588,577178715886418113692707796806582042567509,276871759909884330202276694,51629113452142761649594748070912081746447489323900303800968023,304684285605361614123311960,422944692671216286896063713030065749041002581730577043227208491870,2416720116099134423836301501279,307103759549111285078336354,276875449258699078823486307,1633520203991203492749241836497716188193641,259947093583189105867465578,24339961226686310358480019850044269,2456305175609279303395256869765,232139438260512621669589894,422944491804020619090845943287611003040837439070730861948721079180,275663424097785897677530002,199392962369014254456686341409119445908,299841940598164860685460383,1901679023789758189140256269218,18580588891685641199430918284813220,51628696565447985422812998005101314962100742340040842792051622,20122418465114899155428649069224873,90623271699785607611381680290389634537684812833712,11240904170040872937658983337847238512256394161,3464767863899060678726329682799446992480679122195969591592385955406770,49417857075649465308750421955183758971246197024537684351558584,1904773562079764503189051034087680029153496175875542700651793295986337977397060551,3464762924974662793862957303167066639451568972542135854775396910670842,6032474208757848371226890385351122803619047194909356762111]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 165126904788504411052806968881177940759770792254504417516309796971532717928512127180101412583320346005114983329393385167786351298022989475952770638083939271818232119565835076868492116122340270895373293505712107809894944686263508798876179773071653116202230147999220707947542940801669980631492367832279082406673911531864730701112367219330045801929417549598744195491173943866790002220686538919014149136485723009241494342244521125047722662617599166322346362495811137391384793327236911454549925740313401708590493953773319821929341032803158136536267184134538526227618616344330456232875914196740214620501781846106276115758664060092564526035485340690271134873493263401156062994556236230569452230904644491799950243873571169259181731005184940342789343479775666042458635532582302661830818175304969583519418304187923988756380300501194548516819528887021706338839194458863586928935354110112608129648101647411322730458992578281378711872316665535674524072033974560432639566233555915779268505452530258262935190535121054967171417670619341090866023219499132492821263212408029863338701473219681553810641055210526464784907889236702783638390079873985777070102769954390355187133699296134763689982169276233054844372381893636282391755221960544279629481526873621546391948603546815977233992830608565634087663831647744445881294996290239239926371936803240148667623114370618466285621427675440534930463757293272755050594592829290115251757829843462687760731321521499424166108174284047607046045287801394434593120914207297451318003631340958713141087041307928348135557681362040217832777412522289701607206624842016006442639248062636040268452579327257403780178852769624549588127592697322368043276443749795782516084572960958760434325184275485752828033268834144544997134791205123782934666227380619692441278669643033725700153815534836434469626575291966447071367724462310222414877365645372157922310375792172022250446495785522986135056186846008705089950133265042082943827191886039849228855299196945692687609939876976232369205478668936416156437955585130907039624240625714601940008582934232032880928698121563992604820297924617609366693301704191249407225965937845457704351768666806423373496082264125361680034388290664642691382701472963515225661394323489830056179254255915567513731850955554098010761299658061731680034021345250334404992073465941920406968743234726035598100381141874144828253293168675349864544880646956722737764745943249830858582983510896005071576917351030943130915041706957072655221615503111708144587369125942123384030021717722205437790673527084098797980758152879755739879645467699570825688903909680171631854163276332232644566495892799227726446781479430073776232157789902347792264803470676718500751186735752287181209831030792837795763094452721543731105129989219679898349627440864443013718073314299087088658829180996359620127671622592618334798818759162982205306376346526324227391899572495623021783219363255599767047585658178618457830445678969754796431399048852552049560285029847928071589626554316928128959095052038881214850161184858708051977628589322088432598538230748011635070819512015945932991411137570033499192463740163494989299606614983444318761235310276034212081391642014930627077970489042173890680837151652691266569188882127687016883452193819512534578450579002575503092244479341117389624703507022320999784124781635622505013909695018151311288364025732491471951423147896392784484691926326184849171199138942342281363341774356602583086858641321268112915771201256492522078687307532278096054206142388492824145178476281785938621376019850248264302084123945154593618166695602639368701471262666)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [70455412472758985807693058785398694944,299846662856438196119315504,94231503929,2525699947904505627032187020359,301049538378357577257624648,299847253152257350917989544,1881880446822773258033431028966,28337225564670246954216,24340010752750362258767647353644267,2069125490060475883376072430736828223792481,257528946796050266359768418,3464721778320697875834679038297439029346703625382075949875828222993764,2525695110135119783458046682470,24340010752750362510993420037793127,270827720819327379904963944,301050276302181319259104637,307095495407766263199212946,199399777922234971062026228205148579221,232513542619161862134478397991022348348529729576886898820780594661919895463357,3464762924773918239756117244062084517849179292166966697915938359387590,165507384894864844945265952432606913993,188614861694848129923720651,769322778442371263593230664175083447665709418873791949,33507798559815739810630911367390670,232515751609366794544854798914036879077129436828491910724101385459941682619856,299841940273905687514195409,9078992050567766101481689942389130591036865059000184247297157548991623330013406004687189737416150,305894243776030252389770712,2080014525801965721247528984259043729515993,17039478995369703277633757246130580112525829594,183030554718511271850380636779154731642458388355052506391306746088807185328015500671919582,28383000808003156998837690681732620528408196099129966181580969576985994719,29856974723800339592255804840256992,51629088884306447268783042854792394935127726591607104832185825,127825671862579504742149825533235081117425020334402213754444667706660369274945914703914480,769326068248444524248078793545709432643088379398235633,232140321776483008708519410,1283460491005659575724124946384380746022020347379739342875209148604740643802969245142866929151]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 23227820851447683942223662699138489207515754139604648054501371237984739272820015287701854361002613883060676031369321120152055069045349722483983743464076867157876935163529743417916457919576768226709672004099046154427021050655570467668204297452898408802576118321637896997384768791545485571549310837250518240881107967620945633952977008618601771540224162093989623524563222508368207788839071249716218201426323589139379657835881424533530885870099077729473950544805860424197042076172360442322567671420273316807151646941089946071380015739125425097285697550271530604304150460808957199409148735481831867142739431663040086050513298631999727977058693063189623977728613419059030496889232483356902052009616115514534091760709191142719183698814504491251052102742353996380827565574050317671982644025723641767136449929448820157085442806287459494109434710008030616586791597284679056215540293836169282872215566220984909905551021605778020169973499605308847355699925343189720280430013469781685207060492480694971073602706529210587375656770281916796687870674648371905311161123898144038568257729274128624000282034995030698474658990246550218619587929342818099300192259034602427107725455880787074321805224185608339690452984043706381576999449775032333703988253190861321115769676112815277851463807909433588704324412057843165930603804962049074592731885077592614696936260488403579721383141874096842679643306882954499354111416193132635590002160681521423890508545708431539856730980355561273099562503865919445091862125311749209663596672968634218775719076745318858410313294294200828832659221181081345807207173106778145919565893134715524731117717798359182500522499483694486267801151435090646070278276548040179597842493573401797571464434439858966831846962334641674119073521884673932474967025422200910257963865638660875994027801814354386949453012080325191574935811081647499741423641324108231278554617959802341425494791232156657593415920815288270096089159369403217350708640287956140655364901706260869590697258726358906780004822545689522614785105833570406837365196998273184771623108946487061889799087830823693776182862282909999337494567191844951075743813598704984272893900158448284531486562092351017310055322261165096623299486034976955923866278241943971683540411639677258540945654119167892211055723827315603305433559011985059495221598843282820124918197495899092686949871861573442139848349729263008721580516125551116768343031669264636593435781292058559523343970503917105411141155436198967864937881433705751675847841102383491192013550424754348839027809501132170644279216477774678240009890019897832859684941157089295590660455526147264134457283285676324759985390209700721328554198436755333841624484848483127352165471136372532632746095394096515900956455549111445873713119076138313194482179890918441493796729337421961290222174074552725446661384377556343949226103981678509222842687086056066830334357210991161117620622766205973006858596382457132023787714281074581646466851564296496212)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [696982703330749425451641064552421783807544,221259253295808386007868986,51628990852494009740055787440165359680310987100588035485902463,5665004582732921550186603573237286253338601104,3783299521305122776650426033821,33507798548936882687172607150040757,51628990852494009740055779464067188510896569234513087654438726,6302385009644083379476243219447279507915005302453877253962,2080014525801965701908995551081076813113164,3464762922362603807286045840186806142409343909275460837801576466130839,1425323504447873776466084325581169588660866696289152953337217040965343824479690200520795796359303704607405329043258423311537656768481,5442013464301227563433993512403014267075602410,173989685601549557485475319769781620662800234644347814664250525028684878955048574563450953289549082214332870603301677688835745776,38633471000426479075862942259644898810687392714309906707623228761902472297573185209409550484354663014160057804799]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 7090315206364225027313549724916878968162022506754636880111732033007005738038972548498456898890777075018131513890231487813966069844546739258384890754603489449320634496542802680291676986442167424345963862862168967764891335335862218358166157486696516682145786035527248597254900318399592067957944146207619133306845365263585161617014744601194712877425554588718640201684177239981391658304092243363249309379457983279270584775909527124045223321878702634928911671116901112636662740628554289220496137482230202099061912766458072130240844208886280311680467039778941868873081718290081331949048533608947494700220400102513320243540990775460909342911464600435277917002338776544588601696378787809472666955860656353710656372612315466102586903994049112685588812950054630506736501858833629168624753059985450664451648221363817838982720000389466169223267112529364354000450854003993199023435175317092561955871836661412193372766929782216647794300605005644499160666196972752214592747656306088535095214833273130919424698794432986309110588702152759082788333898424963125629296804385722090884642814249633703143417498196180529962675935441136363279009593509136500325762982623209185055619423858366065899392779112568123406124418791653823397128532823752356080897668755928617733387646920057763493086766572703653391539367854404222660318944284454718527957791419571246925567125189384592887973864011076325238911371759280531653316495450443516961274835793382630589726352048267874179389862716530976590265942488115048607259761070896244872337448650610266381294540441048042656255213839696485276184156910635179128457427482925100993915657409193431522151710973636187170006889918816473218550259100216805606320889096573711654131533208923881534985043363731007066583840583100683777795898895749013166370731584352086992755051711835310484792363696930229419911251279359633402972696042336364714911310087120634663860229554491691768285546095348058590601897256516902368414773620533029466538973936619750388438822687585951493584946483099589073334248901415997728577749221270761855340577363337420898507784401627260263683304200106335097678805432650761057377864314987873667157735727453736831386431750398618080115742392835403782637356664969510941239770678524869089571936546318450972942115864110959673203736338808511047064840632125570154614697916514146296099001614424511275816911533324907909305061781633082694233570491877804129480487964955134199119058170092935092929080331059492377312113240222521215298415104537675100542465565633244253147011241486330416739941413678096148516667378430738872162384154105940426476615508192932794193742091527634503482168258227610081890426613997741203587199542802415939872705803047779912360849120966948556208109667904387620450707778507113470633546652493059976082763255540690024241036788253755864337227011013916224578012012)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [84415146381855834886761147115072170048,36601799290457907308611,23041778061239888141703923252996166,3138889131154653661585979077023686343558736944697031469138,1047147903898251302847691370768261784685606227648937012497787937689669909949510401348113475676,33060024428307821406302,304685908342262774791710815,93911471977828523387845540058663130957135526406243,37634672962157171812453,36601366804141156051047,299839284158740540429903977,28383270460132000945742323537106128927262863591330855936290031950919805044,222469359995293901565765749,61149518437970387446862592061469239414,36601799290461129058424,20447154954256502023191889649477754,2297893587181972508024955381884,31288920815652421904510,270822407454404444525832319,25475964284228668315058909844973696,37339579102378276300930,2069060364785404880003883984700941268330629,301058836564314606005332102,276876482852898320895092871,232516856279787083990216590268171599591193793197487073829604344587995925883020,23041778053987071111786897221494926,183030554718511271850380636779154388354477037496143737622442107285123204833851440063785104,307093723817687866930768017,287752387272158597237549202,2139382854588404916955612620947,1531978879875396116378613307509385210653514924718071553405470570002431078581480320227428477077,252573766086606169696179753577711151255,3723878398533872699523302992025,270830672082138219718518940,10142324016896008946254645647943848,1241498961694435802218873278204729519155372,37191446432922193012910,2327604149306007803070068762802,24339961226686310160317237124540595,24340010744287881575528233358895285,232139436386788674066753718,20528274684314352480884928457844920,29856974723799011120373950611499193,3763492480381246631096749009082,301049243176385011509766332,6302385010010440304741216033553454000556257340604761450690,168167626293144642125350187736642234565,297423793991242609478183110,909319563442604005473340271818617117485255,3723878398533656513543022618824,20284846164660682256897749648845002,165508845267977643415492144741516060883,3723878398533818643129607956692,425574947808184233476794581,270822702007711314342684886,23319495089605336672472,31731822944967077963994,170826487982393919426866406170543663330,379619974628471217819822307,20203399548307973240181484803598568,388082455365773622042765545,165507466282002041278224415580807244014,213349856354515998466567698872810678517,127827554252946083478655571111621754906321535441554802862904279538594706992942209991878994,5709649624617486269012535774159800679548332393,304677643768475411528722798,51629137924163754798804209862073375413248072721813645464873327,5709557067813683773750473736338643430239381904,51629137975059088218639879683143107140444477825838465487907297,422945897874749480773394889386188622683312630421143073282342693362,232516966613362235276400770655490946198915626344532574975321808405308678515199]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2858128129279378198035660419246668795240986141149246853846475562500979048606652380139644449194544879958631868470310703638194907757649098441788477590724438218164469587479389166830361011611786090379930965666466929246088495850765478349517163752387853962066663668745398097185278805545272712114566941623845127798136229835166124073342712561121738423722578428829831974833646975613336747476223281993185146767992438944080970758908213979990741243273104271467163809325154506521048733137070785310162893643488992843489994340990949571188581499655943445326854739908208738496791282553210035912562148617153989685478421528042038424943967610204276906789881761442276908413100088780445361090379322774440863619894535089026991555179560926585507712689620284905288405778132177586613775039586170310688393574642666546218573163363539520159604312094404946161500561410919102343064420338771323119905655543059483604488041810497434627162309845286110056272109058066016543673112891402546692328708051712026446679841482431990419150360510556590184367963323818902715869616961833968945795996154817586481433004544780298341362171169994090579968605171145701170383243222596910661498471541271486034371666362254827912411894877137757317941989448343665451939773977842248383283433497971073274264331925503173372927675177930044971596747973679478467320536923575161691550746581811462965497179368448346902090807350285256752033361374179512773908670327166130978087068090598554728595340150595008165799258218103189326643701805858305161444532421634941221747890299510312031734995006809974238605937990675742432992648200998620056475197450402478870609860877490834655801336978153025136749180511034133281170791933051097711560774426436530869601552969299096701223222330852722592451786569924146451912857171640307572265430132893197307959346553439702105547802608975853128450949783115987706968787914985241918188414792721432608997038599237190195124442973735692640304152438508386713655618357156868787561958851393680637614253329531877637904549990589332270980269831877112737140256274395283977414170303882865838307535911457630645970488189822797340241100691113396224202009952882666101716652492689969991280591765919271316281476017498260719126417058098367883033149618992396813116186223060072562833218243532524421028162092529268640202736248071864415945741779712536731408866807476746605095681129166844572954660978867581528260793666467630524501306917736253429751079113093375915441340836202279680337749935020171881872255870650476075954147357030664352728804013552199826651610913870764497342072163923012467062538708453441531741736133410327668583924174486746745786181529225994198947372950746249987579165706810275800909156901732323997348078155620858473837693644418789525311348101698194702983828171838013279448498019983219514184938615249452521984896733699100428920175744777640130724308828732932766800418733428044849369490558150849538531144921317644920272281482051500382399005826012558693387422076586648435318364669074166455490891899247366525316800362700267326860404806191414436848923108464852259239324405686448850633957040590090855110567861455376)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6302385000508270849463404524178867953849189793053401328135,754358463177658474199298425168643907201171454642104850,275663424097671534777641499,37192094951268534364701,152214456206952561939174475619861998114,85080734143383199721626390246577941028,2047347418577496177410013833326671870896678,24339961177120203982164851285928487,696981374102832860234769138515367879944745,1350402616338675437877422097699664854395437,10385831803403870842890248682514993,308310325320554328553400883,3464762926782664348875485833901022227911567801044967436495814091254344,422945898561403265879494333435377410502689768010761036667261725383,8578333422376228832059231360630779167048293904141462389850186698811742154615538709604612239567576,127827554275158257103888177208392597527767981305744646067479318640474404476001782694980350,11285538356791663471934024223290819878289681154,19797969280834093634738913020619523,51628377788420938104744624381351745902714904179218372644743940,81852522221661427542919671315326594194581820156678,299836626962902798873045767,1904778991269605110565435058891251686182156045250254425132045267315624948283124501,22717259500327315715027275579337494,1434214584138876142055623532103071568868885223693355329990885688205434228065513206996441803546,52913178760787347313158355335574648155752361740655012487298172248733069772197583700220813875123212475966207863604,15603934672380630962245791646980077837152448108277544154489039352421911896983774604093,52913178760783245917549883692220378676719551474459219231543233904211009656584482803450274085880816747191743425346,15603949496479279431626974756883862002901364905491060018454555464842833304788499475294,64283824074544924754678330691899560748140098380217978879126369,212694654236545365822210623772311432034,38633471002666223985045118376929146607454412940753759623692723683445203416751069732264904460896810595482291973000,696978714916436845672630346131976739400585,92451130273285809345071334954054001677016331725714,11374757677786755202008910901901701267931212699,7356864657108652269365480748969000631875487073963955334050,102316087614380915584058037888102841990663971318693,2223461435720159748613730931038014427818920468385000275558492071695301717340761003,23041411592298500830354557450464173,383168100681519850050100724655469582035296243514387390,45802442470850863545016859810803759145257480641151882255707071,3464772801215882869483586896938787623944653344610935336790718847658960,162184964348592895055781212849294814165,3464772795390707903198229054816837634269560821113150789963773382142939,51629137924163754798804209862073286229567560880552266785631196,6752848389999120121840590608462412272283353401622628604662540045138389935610103106370067034781978913732832237,136964036954140429614261586582418456857516834934795240632031997139118411729359966641270924231881721135252776127942436082783671293121545841663]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 107328498723332446662837356263774702137177805115390872806510220251841880711846170309261304284540762047813801202774142275969938435290713502315710362076005888070746674624046975187000899021364480243740521518993669342466505155042661457303675387957013456690264739013511840617652953516335701409915207335951444460548833203334719848414660651387572462540615410739205988198004878985094798491815060174663175050509910511920981769455414980386393739253032851991950449503785490651189758399413806146185130242427979028895587238018123242415281075731607949743348090113995586558531833024846347842532804051479450207306366712086967034686574459390528210496821984811798652954412861549095431474271751490839574765286839650421629459092029364600303805969581501561451202263534821097512694211795057777167575721034278827105268209849583586829002821942717947762311635503909609149061366001676402913393862300954767015709611463822751099453465503145413468477493327592856800358556510973039516111852475720547874533842911872107248700614109959291181369663625002225387086567987776647240216684126927213214582497746546813248473727217605855383400667335617216293609593981903879791176575209030266837514218398953742939304296320957573186479669554754728357823189687099941111970391990716793432061117293244252386107070359115152407506101922898316342771294192093891413292541921287338790491424568991603771777551729861556145014834987935436675573617479228180141803549892262245188072535192075191807007977988861163362790452950049788285131349235278861422581698431803308524117049644792224889180662516323183694854318760890323729959829485136769419295542759799422090648501636957590694365238363453738270759807480295486652650633462166423265459871270457312063180614888376493210274800888931170383923407164881264382393042009588325570758815974233277213167117534824971543372199134863993505398493296182215621714517891355762441591968824514574779936627432043430284481649968770849499285980986172367562090806720762439212633529242097295383225797163235159110897862144398551093621127632289765188438578085353648217959003458041485778516656470306743437038200429596979804070740293655343951218366995940165545023942922100660045527519344326711869859897647823903799907061062286791154384497753558050252498496582991296550882097297508342462019397942192397116619411857194375140175645770709543400986517002388950139225792526023225393737832753942021921460685882039711515276246405655015313694036974667312166088735761056452496588102241748804934426239560832445583740704716374860937421267757386345054799247952332556284838556750529629426453552829870597474029166451737841786848004320971509385954408075709078806430220700906228472752434953801931946725115313719513888935695692357877011110150935220198499429763863402313166805041597190720112389300009500681285297105799535692599659170591206351270389331156043575558319948714891187804734527382292836238795187283222480578989010157871896)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [575684125801390533332465657273529396292774335166802269248566171386342328925485171553062458700149463723084,232516966707735212647886579585162738795059075814050156469598665227830796528872,28383418779332989189778001442665518699867777255694770369237791925697555967]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 9573269335171786530171250299980715855076371590981241270530014188204996044666080178917774734427855366955030438644840357566352740790834442838064051907452703141470725251696190194771421762663492663421128600534414466369990032640569713590254571751841076552006786259410868636724602580241960197125279974427837609968677434712531161856186691971283534307892206965836338766840024729068143190124536795020060364107400258780750309276206278564167836160327052451232017639838033693775853720564716858037675692981962388845251428470783007419796415083701778524403263497689819108354207539926891106855593714520328853736526349198180615157183600695089052556609950237348667844543118939506433310446677016507511937257029393390419629206849699152960608015331316300476684729718999072074000240456968871290764909067726713771567641804785394053100691770618660023914034515001099431975639366241621364416473336070642915647022050809749080416386859592998603044183720954165002161611290275369580355699898429224536662827711054800389032535916181788838597481019458217283505390854279789105698003169522829666606614489032861071701161795579766481467232350219136990487463924884436775998181630462157696282744302944237457694150334617226602482168060521600360984901011155616709437044593946495406498843547767754327108775304551537725206642243221806691154641391430753496139054273037341347322382679101749360941405391499194624040128490679719383520510836728658072188760491416593691381197168672938028582177003076245700536372341834032618875805913365656871810955546151108687971698870076997773164175025492637007687687392383847407582252245050596435304313144551149541277666186495789264829488402280748989743266109248301093685234072957734118393972681694898521592673150209390214828517943144107892736604323369546031980250006292162409090632411187303609741929320159675710190130776741132513132696778097112275001143982848868464951168457566953612011755552465990343690279416085679481582101306919681260744155808822662343922336407665276292216878660740985310953286604117853609988629482175626086909838550017470654780561839541479234835823294637403843607894364928795562553486636607936892225615766756533278439832690376308308678074108114253261081396737282663497204318989239733276893692024526631085450052877375579154329190950966474433250716872465953533235547661325775202065466420950047715423905808240906930577947974334643566345442656494345669893166308022740858535752340971102961133172339200657661413640410743762500986943282863362130494930307979786792321782770333084926979883184508055262006039959995368697071212599518175628251741154837882775424906784623285436102466415085527941949139781084351599164826185799993271216896690047678113478561143056051758535377952323848739759616484074278316581585751834522075405810721936047212261)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51629137924163754798804209862073315992121907378935349690936850,422945496728842429763749227419868118446401739731966127586158227053,28383418787560512687554762123935064921762963615106770683725636250598026971,148887166812645614831809204895482130143,422945897874812340324593395947397112601658460492907900556916731762,28383418787561517097389210953060140836483180183671454061539894387354808288,168167626293144642125332160143993221089,33650734734779392110562,3525789855851890149130914541540,164842770540359809711280381317692567526,8578361954806890973689312822953415668235515594229417715789891039246666325534028810932352814198783]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 988838949793794296826829011584058299342777985733630799887386757397159523032044798123449966851939478291826667145712708510181453532609038203939538749627959992858148973608138687680785552516926592529574772688933526944443198245788053566777935044830105098867970869071896004526167086577083097918695018089924156215342623584071547325096486684720480519483764870597405613896118957586969602682313645274571509196440780298946980249796079464085232106451814639643510711036515019736061069804137291771800639544299595590176804714552415892163012711858405778474776051439653452558151416657838401993930425549587080348594366358578787307830576152859600477916931801545182615711634680418135640508591257741162761464457892223499864320580729025761083433780973569909133196861126434048934617230433342556236414397088477169242715605871262572059607429837111159844926525469304825982029597979690596862279276636471516409350686721732549290309551241307274576859522001607452214215848057422118940828649769263725967258224303091909586786635583963744367459460937990732910210920672460374410567602437338669934283792995649767893013019737856767882800519565536634084849817662571299920019451203013524756787463071493553498106376796367958619836226061885870475732914949594733518015523261450270114814433994945446953231881266275044099486057976964471737066913512300591139192642378448313453888510141585578406276367041336629882346415252274110377726786825641128603560788329330882503550637969338654863518740430909250597450282640155850517138687288053154225178713816158491018083166330347453387933757478256528830387911643945657104290875367441105095009964172452741355318755339233606824483568489602711635976246316619038611153099560933281251847190631305604206434940235928830936476895459724852728502240440509949422755098512123896291836660206248495544744928419798499979546920504829900455043110839326754153406269397466595706907044122578015075990273765302036009268750327064035381497500785490275733828676865859790782923349260810451815651095156782733138062125666383207924965208007971662862991535319783471578466086312561750098728877205481003699853542504864647697121153878505083066543999817792721856842485708717047885490719705215958029554987713101720586406705961147377562303218368155853887800545592214882395734307223248296960778189382210823361504875357641713240778699222834956211369389493594789392236567408638846831664378519544101343976680971766731861931335159238608067936741472533248745757866094602948429462363000486327473053205424218602832983854459706462891712331980714745575426771337525660267059612057171095154392097705264975173539649217011758389825260124484176475005827975524687934638329939670885889915131927019700132914340990495719397222360352719852263982246907326765132539080343659025494993979333107376477445107019512267665317998482415478890845901261776143331238831575316228121193240677683168116)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51629137924171428083824503699938555871300118790568363641188434,957912027612355096364868661616464715104735707112616041,29856974723799454148540266781782138,3464772795389947734522299082261334924506083089006075449926646120624630,270827720603031443093238264,197400175209253154515704488907918062078,3464772795389947734522299082261334924506083049111523402643883355320831]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 776158291189456198551751292137555322453832296423750927458052115447537768857049751624911603832132239387499310323324121201073329633249119423950905151743209570287239925723519337226153818125576601440887653919229555423831473326205370773212790817631344714616591400860271075356291569396993255275763997908905336985541219104971168892582605582961447966148755526746259033499388282721679748045725413312137714054688597865452029144361341696547328690180710021775739606708535008709897813206980464289267240926279488537738716542527324331954050551027319386600567561816326200286026410042377691943963163283510932395881222672082580943972025210633341955966729794451452334193487484730936160328708033360787964650500977299159716535842816535716277765914890641173474267722345472583593730394511736355171284375694983639451773568686489161168421721535796211008682239693089578043357238762575276554758344710128701595727075065592561589338649111487122292874369365251068568232003931815632512079573001412490202928298748081012884586160896569515757663573835341693480831457538983240467727037277093476626619489530950152350263257359657665922578491099668729589836940987292679747328718937185614241169410150978329432923326754106134310529836899904222008265782556570183780411824797953605027194993442917412743446974124620573845101759181126259753703442281072681221931129160788568736805884284176179703560897089394400135123172202089420818285868840732420631146036488488873262103356611443969306747319550918143325690697881697425896719423741700642513930628558919184030394540614621872758074328142707915505811586934681969689398680888809766917060704296689609730055037834174204614237389158740138497083668330286812429270426249676523232273606160181478134182163140206474575568647051513895704490753516742268195422812284657745087914122985827812411179999020051830716853110381469801029357714113550368114668501399605610754742756173497197980042033835085489291853869326830071333107146172208037506064915095349217926211270798058634408799973637837127073470812242444993568058276333810687105696043962242899448372115217120558509414521633870783146046410342138777009127535609575972196610395202971678878146288480907003915895794165618945048416838403817551789012587819596079027271426260175175812889676669151437452850904019654378212192095911080759418259211032025337641971546105128583474288023859509825923716041138964437736628528902482240870736077923890170710818100945536642158578027115427461954211155619275502624520317493635191263139595173377548718091795912347028978231492979363806359985009852257867949356854215899585145306643989895662450932368936952060420502141090146402664476553641740908776726036532517996990474447230658703009805404783454637430740061445763096545516068047191237819204951131430445735351578103801331289697147384936192147159062466852460248782521396270350025094393316902365)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6302385000508270849463404524178867949569545167952785355313,6302385000508270849463404524178871581069370494709954687772,3525801946881189971848659776285,769334106507357281428638247580428216301911486395495401,256320610803686895212606443,299844891680778949317243884,2476177509301538271429878002670,20284846164661863190820631143330799,252571494337873805696006026174830359536,19797890041791246993900453969015793,23285474029140240721545706242749429,1219710258334838891068355997659837873009656,24340010751541436493220407258002426,28558900509164714061609924083758076,18733845666387313406777498394030657804921385983]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 15761695141256127854089646492345181327333736830793188176104852275565068721803335572597877779712544398109368306335621773630654227461109854332345817849215081924480347297886419328059799673509137787686227242761980134073836881055650429402772711199943252747613675795196351572941848920970119917143582719454818246627126378893031813172798265193283454515214558457173337657715544448027980244424434679367941753112806521991529415715739016828540265882420312947291697150529951748187797563773620236558321999986568304109301004359602403877568519052407505500078501807880895956606154704408313911507959924319911468518429449050615677215072434235858478206557371309511233509700691762190974860321420511167882725791486593254037842065553336710618966874933076984973363233799472141426565026801684563016673120798014659668053146703757372436150794222448312703227309090121185971305408175007759749999092023879307089846531442437964583474200276012701677433947183632474109994998053336888832540945918388106394990437856501486962919488181519285693157698690268291424523786372584217106113030768983504017953512318926981704099513556367838758903147826652892458893860379897064960734572383473446471768837737300731168322141831607874998927800293326629314050078343802902575897728024044756403018161828949083516320486534307660951689295854625609333266107910368778424634021865517536177109689734852364124438269850513748647011801512492581442840701549752065919713256168959404695848076007988913235164655190850409484344065325767772879433315129819144733233540888829397982320589868053117167687997983554449417911885352421989467025745278433169413636367018647475361419634552535358369997379639758329121338108356062636880614597261884756753149251607169181826029107061145939037177867763612400037913781467539346855571465856760044343426259200526184290664648926495126807054420905484414501263110561313544984340462744523856951180517383806815482131935711478718140629756047586847928765502404202930478458031945782870665295163887329440768777829496780551906518228459400375146237705246859019497936972539582858905810247194900883467240023315792804157754537642248960767596088351589309191705503619420964516272451508654198253660793739149540472347030001858694114236759158591659201292496436443864582179490202683320680111805125245255614526887371856357352296123334324822302344112992837215995114673100676376512123114824219480012889843116239029895358417272418094331663035515016761518334417441883243898413034900664922327478215362531778752305783903065270143913357830047149820001049223511556582953321876954118647652580072455009911739321988193963986180075433192954749773179446656688403451667673275451965381517557246021616409626338383707936317696875015887033600250287586271394882412607245458128822375501941458827250653507112781823421197996247054149684449837410631931238629530395828105602903861067349455902346417034330923994)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11062389318093752641393289148880708103679390731,2971186667128732985183248462861,279289906697023172663292943,232514868334176650235277716572963258146224529681428010774936968972099982373914,696982703574227463913890872693261050295323,3109856503562993133414639055901,4103816290599479792122311665905450514641466403,1047147903898251302847691370768264195337907824921101281153000453734107015280114923581242291259,232516414514104286064488647027929266584324423917552741855204141579691965723712,27585225986601521151314490605483073,3464754694840332146696695514005665223711632241267553861295975718892610,51629088884306447268783042854792464270650258949434161755501635,26043881735236867899202532417647686,5709682289066254707347074467598609004345865287,696981373615817339209939120385329359107147,1267801728500530170732697531469,2337507670653596796545680421968,3723869934872201469844639757393,232516303830015269495677192000605873918703099634524376358615744506909525718103,310731128745075759459644504,379621450331966111025312860,680636520592132038016979820284234238833760,19489302076080480916635457899933368183316160416480875821781088835992036539550648185968,51629088923230987401666577281600027309156369058050002772210802,3109858921119466405711731143809,276871021986040802896426116,696981374102832860234769138482382531114117,46773449806549502104435078530350984275945426695304,308312390509119293929665674,277154422952923298767151708064971568302,25962722369331634563323470496052472,11463802731668520921364230652580678568658580729,304677644146914148392285475,30107896884559181428004,290170534095339431124186405,275659882268902548737275174,34535439787401395221799,3464721778320697875834679038362778560869894981087348323705652930295080,166172485690399667443894345171471873321,81960142549409503958031420457669419069428312041617338364507434,78746266460891523406947496272987093864383906054051752693904683,79750602738553392329161222580700320490960282925165998215968044,78143664694294402053619260488359157888438079931383205380666669,9637101283743151512620879093570472814601723482115462542638,9539021569127734625685944883832853026850124178295712003375,9833260712973985286490747513045712390104922089754963621168,10029420142204819060360615932520951965608120697394464699697,9735180998358568399555813303308092602353322785935213081906,3120134565952866731354831098481060401323596257298909500807448217831699108954977587,3464721778320697875834679038384559290808866226662007238364203428492596,3464721778320697875834679038384559290808697858353150473506906469479733,3464721778320697875834679038384567267150495655308800505961876121105718,1361294976367178526699416910607175887795517,1372160081785507831076795105491464125592894,28383000808003156998837690682446309714958692541707506921971152268017972543,82161009804941877742474165719211896002253410065316740372018496,671417487764762656424193396394545685614113649741649681279989757249,34978161645170424460610,422939670205163314921225468552801674059959800521738522496566998339,2495990595001978371716375033156,165507384894864844945265943636241462597,422939670205163314921225468542167850262048782395272943100076635462,3464721778320697875834679038384567267718442747964448944767568765695303,22342597011537020489548417575580369672177372741228483596489515049453516215069755880776,1355848463355920025909220346241205811983689,11463802731668520921364230652940981933891302858,275668146175924032565720524,11463966107084809398248169132971433505343321583,33833575017733180078652524452034035,51629113488063913687329410992750023199927317455979237378274806,5871932140786844596013041657840034357478687323325393524309299011287030041630514255419006996974890017367176703]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 17729851618112597483977836268395391629953906932973799781205697392362742320537515687908764043473547875386903051523970196310852034395255772354826516674489236493699537959813070271326196261895322469686142885546525381066701173270771649263421335071982165422838702959523273121993279763196449320275367738150584356911033321371760995947030282785647805199761629909146848320762253721957586445039447650660740784411311470661701417962715165684860200865890107664583913604180226333741749204543334753806346656572241283001929841397149213135963588921283823243531057729464010224836007504374330814248977549336766647724482607734558761357840817177829437979844119163043070549402154690854589613912448527144537636052282031835413026950172654111217025500042416945473872008491648469539878172591528493981605489989353866179988444106651248815597763799561760045573727016901034573001426201401060881912269747569151647343228531998377294384637236953122104359124892298103148504764092368679885112653355149882425314514350754462633522217070440395652151908163731213343327945464417041114653438686918869222309072597144058526801218897439951474953166104307047025013854965490117425934427425229361932140250959162084996663618539374709889914360600297576828232852272278928472083653217369681351230212945726434717144758072138617668921568515843081610452974071372283088880055072953598044611187732687257334311732669056324808246718333696060657459129613356746821083822521514997716384335831195716321096838574036250750317341232013734840701040769263634690497777144869252831853388677728884690298805870724343803789543971513423642422367787150428522112709215958877788169851244090310791466593766666961604482713952267509651791942576565604635521727061691891820365398897503856881778046797749928790938780191219898580182586368178274927804734043121099615958338626252614327578941455703203698165407976757126991987282649744735927199784144139295088718387600958313730447306718918332083681150121408533317804832355296462989357924977904597152200091576296008614535623651787187444933523236443116067635756082247650416339479668992630789958623970151838652954453272879245312612342340379171104134160334373361470019314671359012827641213743709368770631245058219843527599851198986126698936857905782916126130384214228719140647743799715416619746605199716495330150185876427772839423957918636091517273804029878117650686747731684769441430884263009323328643420228299223032312997277232974378869980606067628069879609602310734394145220645389323623587643434431943329314209683015922648143824446972112555600728907603365211268776694489835896444076696801715432723915791027071799949224966036773472032271327528765687238321745985064779022747920625605036270117198962334700773719174845495481352926023472265701668623959684615905808999257974750808564561653326417223016644534472711745710010191019189077511862654489225966950886121211686199224362219770731983211455320193142107364240431410717719241218495422487705800499071116904215376781955090708619827822577249778390892121669456342079141828142797206908055103993173357316478821324333293372472813191657917104394828862246952418899611851517438095412586967103902389462248232772)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2466273990020272877568820819473,696969406425897053925368457537443566368275,2104869527520078329880960701879982013622457842912172528073091670293733393939904023,1267794471994133433367439783451,46773449806566117454382389978762281857601324234268,24339485793635942417332294083851806,150209831821371123277139283501363106159714514957953493600356135962224130666692232711353899,3109777922941762106782305302255,295009336624980509334484731,20528215254728510756178784722499443,1904778086643813575990997152037997470316938138167963552047920793040996528484169589,6302382007352917595774227475006015774121441596981414115193,25962752094399687247816815367075706,422939670205163314921225468550143867234251513229017163185818580859,10004900213550964838626882380086599007498465132287503021948,9612581355089297290887145541136119856492067917008500864893,9735180998358568399555813303308144591181567046783189038974,9539021569127734625685944883832905015678368439143687960447,10004900213550964838626882380086603843792111458756945426304,9710661069704714177822079750873744480537313547297693808513,9833260712973985286490747513045769215226812677072381982594,9539021569127734625685944883832909851972014765613130364803,9637101283743151512620879093570529639723614069432880904068,380875801507918302167337780576301318520946808752308288669980175062894585132933,422939670205163314921225468552802647783989084658683729259171821446,422939670205163314921225468552802647615620775801918871962212808583,10004900213550964838626882380225268847621857891693438089097,422939670205163314921225468552803621478331988878217570400351991690,1185383431360438742409921844601170427745915487703709579,21614096176952372087953619360227310937609379488683712409615681908008401758664792356748,2786653348949396088534946661656039226840010395242077314228317756232198717813438350,3464721778320697875834679038384559291376773695564254010234729417848719,3464721778320697875834679038275656968800503025237658559399446595123088,3464721778320697875834679038362778559328233763876950724380208272816017,81960142549409503958031420458318565138441607634436937538254738,51628377710591224965969905829199234927672951256184588601833363,2727367799259890196478078317331593210137760465667434131969612033156105304741951381,22828264234593452757278283052286285320721789072723262807808377890929493907352285788055,135287524023171754203463940954046407208395973727109789544603702152998251051738113780529049,51628377710591224965969905827901329081348101113929050271922074,422939670205163314921225468552803621547661468257378979794751240091,2727367799259890196478078317331588094748214445950742626524596201029034888280717212,15603719709787537199969461124662521412043390049354749666914546467797908735547203532702,290413231791265024492672948538264158119491439785731165385184096449805115078560,2416734624242149630103517411234,34156746505225290970786595963877283,1742413216940832195155386025127122006194085,51629064364377793236139004008144125193896740421954563185489839,34535439787402737399728,232516966532472522247604915055770777589892435679492352456846024397624113018804,575684125768015729429663615981265755990353584863263724537889056196010362981569834821670633313538391062488,1425324858373150047294016151054886453944324106090888632487911723418970238145583940927401980194945673394552746249932501856502041458687]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 6138900762475851127245959567151296253610893819309165056618432550132882541321131637860584591552920879953184519344075646995043437489902971155668148633899432023881015902025727504043142842024599317983586683450077820845977332000622006834690106302131228435068246132678729196733207189345298419944294872515620488697914347466502080982417290904079896489473066412913374703100142250897986801684867586667379148165849586160063495541088082194304203165206066329783625129194271316532325868217610668650851293802788060123135648255290794742972007416062422237355693659947533320734923829961876328793421324427833556866477922040691402428956583383014628179617489281126896201795331366357505412323963897199990995624412426997798085841147037550192672061436859358045501490514568311835960992268146194134363242815538594203167533757974599214564789467447494687784907569344076971784723676859963934116862993596101196284906805068069554991068426980630918415160170271865070186832103853829087217590289442806841498107716748366943637273331536744437416427352431765042614809922722277600144047057464116983043470063397082250276008703766552772337778532597145898915629622612364000965357384256525493308208386409532830062027690919148014795107235260557578753910214771383340408536235342434193247870588136642238668334532052559871387783690804983246664118222342038822318816651214778107502865242578593305901169870498850354236779276630509105027966529090668254762040014782181644318748195618409675825600498214004213516941710568143304478954380797014098419607442953394922448890660353880300609512816719614996103161041025723552650692499291341458470125522220496028405654209109173571876580546240958295713646605552327664589977168008002604146268214718794686565701491922108989540174200109911224209043277382845090370782753196666222587801602583064451183437790998439707703118509314676350957117891036403599191859285356503484873931336062893463813526499125934212867540855790105563102984235233905740966454071205292169707456641304885951984105902589687118338323123455052459042513045504379290146883329421653806893248915318921387407444101516640777815562189603331698919171022495144437042672795773047859825189237516094945913109945918152469969021530896820023044814564658125203841975174346693655116685429165349157615021359227069837676197477936877849164804027715117057500221119263074243679752542682539559665937500807417148146793300538204959792216207112772347849557132277645036405823069383222679481812585653579858202654424532948213458960437710617605014073475879406571311217400064519692386736660919941797907478733502781864073269256783676107357614641435840189074811567491912596606043094176949866646744897719052253978748971271220955429567058893284430618570357895103750805746929460226886222154974861026396494663568159826391365017485326503291495105420911155354229677483956758231487108391687363755839310715483205974536762149624306293637114090527894342151235915380887362661734748464361737705348376635953695422031863278203979486722848677570905829986195389)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28337333772007582906453,152215023827184312238058231641702217899,769322778442393051635708543552089093332592418155313330,487120977344787579702836864304937531147664645648875682849054996661,5709606068474520388889212462282113604861835446,8263985279127315095531800157243795786079333228638954993847,24015492190628864552934718363154616,696982702843813119293798148591810379397305,6302382007352917595774227475005983131204877825413349128378,3109777922941762106782305401019,3464721778320697875834679038362785207902438607737883525644113786190012,3464721778320697875834679038384563279709936837139813655282058450057405,162184314865784846490311425783475124417,696970071039894946382862043457019874261186,1185383431360438742409921844589080579506160416383744196,7969746135281064434726997528030936422824535317179703376069,3464721778320697875834679038384559290646438581523937110115330874816710,3109834742898240070094595471560,245252951073917751644234977377365833934,85080896402679372780652826090961942735,10385792149422749001145461331376340,1257883702847407281449993222516,769322779334450082165232340106642486059678838493198711,1257898209957242648199701641600,22828264234593452757278283052286285320721789072723262807808377889010978471692991773057,83085188219282875150287780710198851970,51628377770457621078815403972442560307785055344029889268726157,340167645135424327213738606159184475932618455882165084595454036599241602906514,301057655846588688633411988,769333010381129283251368395842866540050123898517633437,163512407046634375721274707653522176414,3464771155711644358245378266687813423277649595042283016405744602233322,1699075014800109033641599672378621922768519037078859961679128715065412642810129915281226152438,392919487404346574587771383,6302382007352917595774227475005983131204877836410345142776,30412004431456314451080482990401823925851284209056026753454051739530301338379100527477480990709977702608825574242049184643583]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 818253864704206567488872579107035851423441064554996303304323125266087557593440319788217333999720465597480205044567041045481632937275484401003968587118048820612156986552893387465878761908320130803954111811608987258540762669546061622291571549533761925486457794190329093711799497333255411890399594260733326702195747472085142424558984914037661511095212864368169762845091628459228061383617353413861012950822852658417152309818272717714396419339938287218853711045325780499113955027732254490225092240340579413572596314581484915843992431297803114826028555412000831366934415354111251105126109384292577763640585657195917690118580226538930196811649166870569032368519404162358378063218651852953924049027348296700153090289256978487647150554733861034001510139463101417914353694515699453478100781842629064959121442701880440592408721782166117160163934993839389486935709072046666956850939452394713731266415359507664415324078868464316135042478491667614057687464061166429824822211039479392445358002505214627503467831876779467188578220600957681385534359661546811755326765329180744880561841766561916877920132164962371241976210109516854653862941289465630843453426142782412400191133020875137911083266503101319599031089825472511213090444674932073163730823394063555057766567249044321072511471738078454939665273707976618238691464110745545522441070150998851301273239967917426196894584615590199197094716882680276745645152494008125951703052338878475319255656575435534790931746576088141718384945343448777960740012855710556105297330515063669386356063100367190157867174327164354616698045799990090528512442239209904844198382952643195761236721410290017326981819748196317356855989671954130498438102722482618629077433371585228376183717342370722301175902423401566362862803175571779891409726469054054579666269718647556004845615137837974606483231544231263346551695122499062638819530951194670881237830858580940070666542128147140353885986188688826047947516985903124946697854835572471671367583400964222136713024340695190752489992919310599850303175517954762796192463880307232158335379423529229997925934673237365597992076459627390428807312625315202064726151571432819079945856028862577441342673637906469375450336053252364894076621366944309232164563280903479580457115187984494873821263445518099368774689928791327570538639567399329004741977086251659093590062477172226695688448476986597334140739013326312020807864253331632147139398462173350998758510221677927692283702032535137579328370024360873005601155928777464196116691820783174710345516789028816310351470842190877800247278365935844110852450201101314686211118718420872539394674263393561385076777763205908401303148367669601840087986599852427957964181016139124855876056230160853924385869119070121323387021070099936947985005385845330914796026242475984365434011011809254023711433616818406890700843563412334313379416306197237764925915494004487690470379141168190560332108196128963760797890986001040)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1377629194755591236724185251129220162796192,75110144357079076757814538012160080546,37340443892466804996823,6302382017950454944800509569271075613390463669422773418875,2379065194834043080643976794389537002705186911760527178523883926641790436695128968,422939670205163314921225468549479577883670568096311530806223387530,77103905656923706592079835640368348045,3464721778320697875834679529039075918862188616472376838396297780575119,6302382007352917595765586519180612175471430840553257221009,3464721778320697875834679038384559291052086773596970518570082886630290,8999583138742941747543806730276001019338218594604502399891,33059411998117091916692,33060024492088888441752,297422908529495077502532506,307090476037699436668730267,2129510768263911259776335068060,218839925862992428948929437,3783299521305050683868794796958,24339891873029890508270741239020448,28383000808003156998837690682446375059807938982899432319358439807803374497,19797771156020980372297468034071459,232516856185394357349848052328344808837099707285390871977444157783109059132330,19797889998264751588655474400476075,36749175161640532425645,2436561008569273250905637698479,24339961177118580614623372737952688,85080734083975371739830841334800858033,10142234890049179077453326530689970,6302310171625420832586843048442846867069453948259942185907,6302310171625420832586843048442846865003418612004472404916,6302310171625420832586843048442855330878356823971252845493,51628524925955447460551418252843821352953927686761507221093302,34093528557769791257529,36749337333016076434363,36749301304219056389052,37339579102378276830141,37634672962161467308990,302267762221753456221338559,454573966659204268369427392,276876482852898336198147009,301058836402119036642311106,280504588657459513487670211,379611415068972046080719812,4090307440055771812398194146245,3486192698523052831414101720007,2505867515848834523959157996488,20203538195173783657722684865166281,24096701071719736882810317157219274,20203181670861059013253103628598219,20528215268028023045654385540905933,22068380863841420268078161786584014,253908023169185268706937721962045553615,165507384894864844945265943631678061520,85079273245348761317871070309357370321,332930639558092064999765419595775749426971055454075136657441603500347259010002,232513542619161862134478406975604377507670541953403906534374348157499175091157,28383000808003156998837696163389720015027064414244598368026480641039055832,189993080028248284840555988253210223430807922927238759885095705967268547708185240092490715,1904750941136173974605647109944151060855085648015914451602041540668570506034592734,175075022477890154059524356946175728621690090782880289305528038111014920418153466845510623,301058836456188620181388256,281713514368987754022616033,696981374102753593381905757600422527679458,6302292200999905391355745600922283604162971303749640174566,422939670205163317114013409250527323198438865289055250100256160748,6302292200999905391357739443123957881246429346973424729069,187015879487091314470913273721383504616944469084620962370098902933778000365283904213793777,238300763774381030883461410627235009562927314226013714950169926881834191027463553295684630851668316397758332532816633196392528895]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 224005996940791332377942577690185228739659374666617017651784181211879031211767647590261174148006437599464980235617358210945499163191658971408353176178525991015065161373008486296077134611384053363326685193328854246440292177401984687691137072953216905328300595363429250492558078658471589073792540531285035919726688120879630063444852333230317784662405021807352007410325352463463569516186377148388991102313999880641804546485271066595131383580658612671898550523534001372122078876360183574543441329027460188707599701633984325751646305582067647621297269187565159527372590131086845665583889646137009046037727753558245644112085044876578041350537602991976377898500739962265933898680990718531266384327220429973619420084923102882929516002199139635636651600493410565160283479697189093978976377344177016187073212409501825311407345173134878779388121850035008479985086262585020907282359620343185935090268891105823816289761113108381284673522077554309720452860326058150852187157169704962469318555164096421480486835597927629333996223623948366627527642527239076880792136860006572400443782930699621601127734893346939495592319237519645844703163077217523459357010934975480180486934880766004769040973504627938590163408856360754006808107320692803346234495978602852991731036115743339235892953314796945280399058265802951404053630063374727092742210117355301218698502995969609724795278560129280020506572032585308171811955128771600149949644730953497215521802686392492599170182407687885653839973937113200180831718175025954348764047395158518114857216974766585293770749077466825929428722633471746604458900564590698271412287336560468300260278742546180934818312841824018254121846879957572513068560838984849521924103818484650952961855118200553160600705847985416733695719798955560784071615137396380938994927451255537740484569779267676426077173653219998053874268941322434246076782175930808020356915475195836691629430907944830814031159695464870646945076818642537589350418763244818196984179594012170530068406765554343968922413902145399085170107886486350782780486751552578883666278446110166578293450991540462934910631115432942190406215977782630797656022481604231499253723045147938403969602841483779981303842670504517315627584684466070946701649159763690488476617637381959002710858237999966125101730561300583114914853792317099554599267210558622658785278102855867638060159186980000951113883569967195477736354699834645605292815228073594442204661908494050838919550071448915094885137316092207936315891852873330381733726568616078879439057837219227862529863314541824052165793515782680643465227915851287126258644353114139312619894564846959979412118454756692556888371635466587306972365389905823037129529508743583480868668484207002936626073331018418502275357757989459766459900608218644204907881677269948915729836603482374894647160602498694532193130743594937905404427588793732705291894850016020814260141219869602082817314426161232873496516678758841540682108100438215004712214984114006084832738190466714512660727701508663638303198429363434985366696108169988573856847869233683518351255087464533903048798093841423888853195025490984858168)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [85080409377202842645930999019253578802,10304583255039596334212659381976138,10142323978210678118726260724513868,30505942512520507894598563736075350,232513542619161862134478394997867396524597650605113648289400784279706008206467,5174360963117194438887455758878790776087788761,3464721778320697875834679662843541127870631993825992298012691944946924,34387865828215995055341,3763488853161065929439658786030,6302292200999905391357739443123957883018253526772034747660,1257864355311818869322107763992,25962603507745050016952017342151992,769322778442371263593474053115717514800585119968443707,305892030635161947978448192,28383391788122137969273872325917012574474005804148950477478285750992026954,3464721778320697875834679038362778561356712437746536885988579621354828,13203641920893782702312004390577990345501228369,3783299521305122719464814525779,310731423965038532850400596,31731660751601301830999,9817805478960702360943495173946715,64474454428924465145944010310200114525,6645669987972936461105385696573126113299835302930489458014,104510035373382395821664052612957919237990045498726,3464764572287148110294470299938892452038102419615943252262616546327911,280504588423245939216596329,769324972122243753977886114311870954840205904211000684,270827720603095223358209390,2931578636551375060898769288559,430394269459054414750072176,6302307178469086253544815446431716012988320488709003066740,769331915280909800077863596479623537663562982079511927,290413231791265024492672948538263533611523565180056915566603847969464883527055,2831117511216525507577597919899377575975731009419656376863374246043306553222020497,29856974723800044570508589658258834,310730390442896875689917843,93912497986343528045343736731430795977383004781973,6302382017950231763117969656474680108966965096024076893590,298638475717465376836861343,769333741131947948701853823142162947914740834700639648,25561053909468542238318734092480738880307184713628431975754548756796282181143164665253,23041778044314926414897535674629542,301056327482821820817915303,422940675326183467305967427674296994028827679584353747314526305704,769326433623902865610743249628197072905715313869766057,51628990822562457322724943632462845278348328422283263448890794,51629137936148068626341920388320175791068507906432782464105903,51628475886090100734817394402885590520730738057677274288143793,3464721778320697875834679038384561285624504696693925321804057601031640,6302292209038922752696842299790820647135744226538303176154,212686865177129276496447943445840838117,51629088896290760917898452921215307029533584091355439032614390,43204940484966876809023267388385050105,3169280050826692269940902641147,12750452007071741974136967134741660806755334772670089299450277930440281451911617227146048175783423]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 160361983469386573683044200915395222957509407354903688105868798139281155159590943769240624346886519341468046036957987952719524581274487611949857734154151648318922961110560787748879253113351969225010810026396552077210998646327795803160994793317184138296443494351134406216843429629312916666734417539018397704057971247707586892940969080379105413339468167263256875430893724586893446485845368481589267999416570934935862961231210928262146988202348076794908977387005744174383983077732548807066966125035546657953515408795166824957510905711633094324322503071872569617609002369406590451036567422241977880958768899352458523753758863107461600613509997713275776040089388059683186552723357655994800542120506891915543415714954850252438212780693713373555019525797080719254681718716211649417665324006825644728170367429297395302702375846164123700022441032830773015637695769110394004013416184305042520860600503655192436234250694483768944826583614572509086548084666978900510077968593017451944009122718895902009603031808691864340280922949712855916029394962838077235081122061929284051760166533197351967172360078771758163507816628180785553438473861676905799923626473064246272968625067565161125704645638818021860617127546731721414754237850838831623460525376696300812334305281883666808340670984090063735274342102298961739321794029742999093642366569174971640486404594724256655573807890606576937172492778776881265168855866260984341122278012676721651131672030111021664911710948171043010009469721439207948314958767486728809967773403654538634013250941285000193584026397999900791374844080062860256839301097549761777452177400135025554497452187715072789341874705861624463081027719383966704665789685084377785384945743004836367316553137210887694397290896921963875764486235220094487907935686862286590004879018980751242332223122905652186813455296738011661493364691086950680616541862058466408303021881254481595880064419173431222309944291001067824815288286371269816508377766577326427136541690396316209808967629028936522553651885839009336072306237945743496477159744026564371477007249780278659448971551593391056187883357580229448467217056186787988321300594993724536243580953318246774331728237228909708441889585621381212194733252874171490924037360301862027327267401261196175436894170248758451745852920040365865465364399767327297136374821068579951532907153280689987157247682967353264357894690977731201659728461206744453023986190499903572222604148102871694405854163355880288107788104851487134381741778911398805888125676305236836433931805621244091959560268670504260905408029264637535571681714157549197803759330510018376361129016924110217571848096964665736722694817510299880096094855486524695062116755330416482651248942518889091034212956969513005683828302438462264830717922508293477086777413509620112262308546281644989529235382362233919409891647291417047293740185377692737851302039565599060717304843640529451628211029407469125294458112842041018274596573035014988054461881684963957954171446457284404275868384594830567415343860485423252667168867754300073635458747060)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [19489302076080480916635457899933368183317230906696913308236793141687844353098474372613,12750480553924838746745463324821468384040693964498986109201094970374842083216666515666353179770387,6302379015660493276110650991359290402975418958347274468923,290413231791265024492672957527960774008739782955979374747487380592864389283407,3464762924773918233766151802179588182179347868560187733426507762548346,29856974723799011426673701659524778,2831117511216525507577597919899377575975758236662038273258030531291783301057396395,769322778442371263593230664207724444795293409594850997,232514868253286935398480377799731370990626997534339976981926935870887570095800,6302379018949095141805002109570315833636891675562169777849,769322778442371263593230664207724444795293409594851002,2327190338855725425094216993120612790120776224243739144500711099232324492799917757,2971186667128732985179490139838,3109849254287756101743765602001,10304583293725074771731227631075026,1047160340257867406124060747120243890954623662491349772570258571150164914935830910046309334768,8578235628734474672928287709333615350689936474111884149168013960929245920263919829212248339889910,769333375756538615976124272252386840153966279259864836,3109815400085126236027799715589,51628377710591224965969905827901259756705901132633655921262343,3644650234838872595242509942537,3644650234838872560057064111883,769322778442371263592987235631244177103342403526082335,6302367043769831216152282606761732209829957336141095419681,422939670205163314921225468552802891262036011307276196421877546786,10304662541230402149902887970324301,3464757985849471332985965284341696220519589259247920460641961860579150,109983440222614745822390717655264874065014176005998,422945496140238416756576893343836999789446165387130298138443038618,369126600255858470284663618919263631470218172200709739916949607144852741865371,1904750941136173974605647109944155445939866005910476057141326449842724068940988317,18580588895314337353836856132779934,696981374102783342633197795423546388791199,3464762923367724812463518538363869959560594615302267681751450145701797,3464730012272144030966191055267185448822180126554906351002041313574825,6302292200999905462145112718306449159670369565553506828202,36749301304219056881579,232516414514100995055374025575606517317904526261765353337824653647820893896656,3464769509403691559728199829978041838765976160650772004416535611752420,165507628323392960800502673745653907432,28383337896203586468620555602625327272938633903073447874859699571323748332,310726995665383608748130287,3464721778320697875834679038362785207902438604111696362610584967462899,6302367044866180489714734810788911557384304020386284486645,8578349721152598373713182741565799500626972873529565029237037464061839994442309188621763764600831]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2346588640378579474945017757570371678048718707503963372704948624165707556077068758951716337596457526639576431093592768043938072190939189331079550745968461638446001075217809337977633349545384522955823151769568433773463234608672874131808414438823642426468166396304547923124993569205400840980904578176569552333022212522058965367449247312202898995681854868442450882616071457427982401100024249039209903616192910382325839977470229818963299870856945847099054189452888145915914583747569066142435351454089224151627690437579286093711625825399994190326462510829706113003599048618892947320404401840989158893597108043511341589966478485678886141468378684373840786189591994871683745382901289093466281714014274956442035035449552087801786603159875459659923671065292463222388170121309953274159789122285230342760466462055108915233558770094309657000761504703590975532285533308217689326313177274772753365652097652786868007436378513752208500691374139585004894528712132252295552593804787007108177509689707534645541454553522032933383171836306504656538381781978333613618484202235482977296923912750981279144087682074329201575807141213881760985856664448320878509491786426757367245263852949983657301834847627392993860423285692772677991976682494111420123535058941061137439505863824147632504868907771582400850459143852115002447026571603824357794161889261108043385621749144022195142379081141472082381230328815605986338525643617749618924437545440931673361275901996142344183062991355480667609933038673700889334068757913351088887670229464161820970019453628761126664345410978552689007686624513900152615893512774809344509986495819102209916447311897832455129315925750428853327434369442797517158306327804381687047641221589608014722641723762335511635477601794353585471467334564012962396355424118283208894841973833650804912085861860147172687913593909899793317903945815966887545670034591060449860953138521513893073688690494124942741896308417770594389678279721295519788648703778194182824066678743503466904838919627871103542333764487648516090380193976175602367170587338012789737140580933423934580474931388771413657337855169695116389171010278029477675804378033287565298244374452582853285001568611242242461736217685869446650035697448589437298776078460578719711870259466503562036146965567418376001969861379418610798363522701905550825570902602025771787002314320821615013168704753716112002706163294322215006373442956200408827978030743557076365929778207425708270233180312465681353720867602168301504972292825710674131980482940132464416732074095952325419130176795029513737767245474331550304578444957613434823412777065478015667311302735452493898306332897297887982850718019407962360951527855614909711175715941904857090830068719727463122576930884904567223862462643539772848224924857967528998233166281705483695121341196780515396115637432536750768301736226622824761160361677902593410838483350173455065940638116791827790659896626795969933405138737853307681523196132359526905208449)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [4817527259872215459177427962882503084426281145,189996540651794403406038390617693376641800027678483008089677989269664515434504369105453397,6302367041576151327328345069303042945184302215923028640148,6302367043769831216138324982490677549437529233600084885909,277154422952948692408208216586257219992,3464721778320697875834679618242060036866056160732646654964190447845785,304677643588342438729564571,304677643984659205938889117,769322779825169928355193059005015277696953350616433054,275668145761621463546249631,37193104045675904549282,169105504099037245870029933828632997753300965748981286416193344605576637288606535145111972,232516304045699780350939603475539475993326332260929495146998993829364023869861,422940675326168497144517846723953426143013963945275553224500625834,297423793991242603572085163,422939670744652637717550320681809812771011045978866198644778254764,6302292208673190482430309546799327958303171621368863572398,7133802969120096687,93911471977828524280360694304970054871728730325425,3723878398533314187198811390386,276876482798848541182443955,3464769505385954118247448451292720634282158184048106398159912874459576,17243091169444481678384830069800812653037323640238516835348384651804803153967303770554,422944692793911720271425597381774557268218523097921048090651312572,422940675326189456905052640830570971928310573234462599426545729993,23042055352555132662802367977931210,83083646369913287366921568327295615438,93911471977828523387815824662017003361024252592591,422940876193385118498799194490714592987003944086650635115528896978,85080734083962072817891212690069275091,285340734747882974793613793,307090181988676964978180578,51629113404235100944582471475492699847407612564787495009960429,4868362669401098509501331524862452,51628377773450776432139878527870444730618970369214168893407733,310731423460564987855553015,10385831768342660890769587916554747,2545511825121595661113846448636,422943688457634050729441387152485620606829864321325507095022715391]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 45361505277574565627210849446574415126786971737322878074527087575472622553394850314138738581922975483668068577305176356904112926199463306577933727480870434182803328140860020151098804801293918592010927126210387255844745481519240161803479246184416170833148397033408220500809948277831617514892954355097858361959225861123391580842028029497808484360328965221970126435638163277846726923456871045257535693127973913312012055973060317126000727753822237595020329207617000981504202221489575114801040136545442313543843549641821225211001431363251141018688941993935939725647098801835161565160637060796258176580867040503348776484613680924314854520660518186186933711746623625437984889829149135224063707705982581002654218949168002448474398328896602545719247599235123614718331431096329479535317790384745766774771649642323946140472809098435381486666728144311294029276661934274509742034105709868985441550623902378674921042816841532432715009753053365432627253493904559224860247982563823536569607421131881502003626624954225865713826061714309788375906958563419683891075712677818424521487941822106158512339599722851244688955186015714928636382348845597632153538951019947989599532709161189011929605589294936224788048073991620318477236067313230121136143930795419496343602196662542851331483906614297140182006014018637112280306898130675233311337129481211264166245710811862445331259528351385309121544461869942284923424739498676045779390978012786787051653103355853676250302926412424282026326934113975715106130489568430102127165350125787807137895611906115423934434333885833648028894282697753645051907051978160934370029686380931670718175419616601580629189702291782531699507873298208966853351316274115515185723738636106452795559454755422321900269844670080692809655714995328988147424840364819439446468092046010519019845319420797080254240333823906477491654858206714647023482614451591875889992403911920153768888291715232039562932823538234942087936114248314339350892803774484981714635475933653363529963373235930802209068656030797326474333916237279431697958429029770788415621386079979799886999875799317132484071325292863177966970698192209863532350006120013643365497558221463107733670174265934043414641070390183313959803907438161622683130939043461888187358454192396576749999590984084095052875486155504240782711574096543115486301194612500011672143988237719629539107012779620699010106975881284356316963793952428678498144941730612025732208130098879594937811659055578019403673667673733936097203992507909940936341217697392193565008296550288696741521426913554870861948339955179663639264824217925570577403064838577573822851659809551568652044764962865377200634466856981515715091676127716261775359226468010274800961488448345789812116980361770449542282868476154415984881507828567605240181551025548352441129880269642334411751953652768627936412360338084535523887784776480863817817173493734423042222304045249607541420344997193079395185046943938387300311249333496078099998423687564)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [51628500406018754812062923646595215495845433360379252787560960,422940675326189456905052619051170098733176279813281326609466835459,6302292208307815073097583492729804725071309795686322979332,11240621043146270847550035274982783819313070600,25680714168521618997770,189495756791838498198400606005063132844549125918978954983936085822988791638985046787375641,422939670205163314921225468550143867353114311248356553465402802714,769322778442371263592987235644549444668827628915671579,6302292208673190482438950015609185147780293639077398757916,769322778442371263592987235631243291533510678711910941,345595399318423523874218496081466989254853300373694811832706944841380860969502,12283204842964042893613056136517071281484905190587777895224081212148242265922661547389853132374566,3464721778320697875834679038384567267718492270401723296148114707038759,127827189972884204849128509169951646851043375062800121220570613215727711226925991370572329,28558900489821015503961362915050027,85080896432379053391773967959612080686,696973397761173752458366480077894745866799,1219699621752266726421557738264865064927795,1267801728500530117955602399796,85080734083962077393206224299293131319,422943688457634059499566291953972464606862139893372639845855707705,308312834077754950122193467,20284846146524433545214508183241297,232516304045706362971893275492186193099118804088013159190361889305157376066135,1238076657496366618994812568152,3464762923568714700563870747320261700661009122759057627076193697579653,422939670401349690589746753833805537233480954487137779256223253128,422944692793911723560740961677299493655462082445716733209819398796,3464754695844938215420447063686942430059414656054090215535103775785613,20284826335856732030056890752549518,769322778442371263593149534536668840984002632872837775,51628377710591225545854647775587566491946067998732085443871376,769322778442371263593149534536668840984002632872837777,310731423892980938812474002,310731423965038532850401939,232139881090491981160170132,281713662087026933195391638,769322779200710956488882764384396192299036492218942104,310731423965038532850401945,2495990593821332564853233468058,422945496753332425036836939334174748113979081313570239165945528987,97342537240033068741958728929816393922289790728068068026576524219939975047519717198772322693458051740,85080734004738746006905368801891893921,93912854798261386893015552222924785696174465532871,183036322461485494853039111279965829789822831517711247844164736431984796324664547470001104,305894244352561382026789841,232516414473636391481804832592575415187245323288261498907100926646926699840468,3464764572287148110297759615303187313009647732369746399457224177402838,297422760919493896913404888,3464769506993014774122328831116954865976222209377989796430427645723617,93911471977828523387815792021019873766036535722979,3464721778320697875834679707488598303020155424539522651079236215882742,208698613143656344002141713399720887289,6302292200999905391353749243870201296289350863700723418109,46773628168939661018179837466429236898863812264959]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 135109637115697939551762439598010921104692649812852831374869151033561390101511191218597751379378084114813479826139857680630468837563013290527423780235399347946529011520793549819351870245351632302720851021819709173865200592405881906355416066792759800791896987646541947277993483316106595106394350523005481366077299953273302441275290995734795120409277702811874721032097787926137678129368105833364108331878841378157528222910570233924849827129507172672781528139738239566111555433986655446815462791225202427055351019836548398987406061936982860393975275318191768511247759656205317675039732992486591818707576497042118435106473501171019678555669273355750921560557978618162035403334206517598263460426240819369808213483805105391946937348804289892689868130731909143148194909800952418397408997319434583309089065425107804340205159181663134266471858222331955225256514003220227516387231140533559264417353359316983208309792031457055126416059996224674112976736532702745277328456027001089857662726026590570868378756588334980069190560015138543465969270505031681987245683689997592353848881431856549140972233003080652341572285165017789341777789638309544521461594352279175689705389036799503531264846028220596847187596700766705023785667711642344994928938152851579541621938139140874997482546471679331312608038276141477611912645665689387468951407078606471638413383131327649327770565504728269566543507368655477303446748264409491150169028002089429890238568736539142582310710557924564615940401723637026478955025114849848016776750393281584066326081277957420947800143649395656720599891308739753335553249045079914947104943315130873671055019036045085485808760924932301221383463962014230530991214791476215800735781498649663684431250558873652429950301676898575861041256459032177762595307753076283143314298261624599525907625180032277257412049429767253769628953917544735003254761105457072459839953529096474302610013266676888970305938166203820719542687220298443531967813379176446903258220441555166128500498180111370575575176654802014760553214537989144880856036148024380465086735872348032129371881249361374449682477961623779871137478331157280622230149697615320886490865355386743414881606840708877829170010962141029664532866317709246342612013511309425968020152011058312396775757206683797464499680229272737803370071071464203944688795772706883164643625544007906766393696324675589448844292723532362085158471143368176903219887983962246304473936144145786100081400366008506458818911440726360416701724027404028216111637119700771397863839820962612453733259383505179502018870967362419318098743118627150253904082412171929637980873208986248999797162774118240366362528889423085037545382667764321495503727886574975721209428276446822452346322600910163774693956461082084627072372684207716539953752788430749086711555525830524651311201902689974447795430507532076571259198332592707255746608372879399905242957192002716320145368862032562627872525795926863928299528958536277974208554000984522798248288462607163134880716747093219129710712536173165515179724824820688110420)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [36750094003724708791331,6302292200999905391353749243790963462368529609073781818447,6302292200999905391353749325039453792153164728286500537478,2608796699880878412364341628682691676928038238669923126102299368820095380379124872,6302385000508270849454763000317232752836467971542564127881,6302304185313732999855638965196008236715746562792882619530,34388838709089866925196,377257298719252171060351187292587345937082452576199109552435533251280045524121,29856974740725743968921741038109850,499305107032317927720141982,3464762923367724749603967607520708941109756197431408712070210304525473,3464762923367724749606525369217738448948809642020875065938282722804898,275659882106515650929116324,4090307436956430621619302417581,3109858921414632362676747093166,33832327020620519869034866661999792,3853654165942796683932514779561253182137111480463515962325746122271747239199604475629905960568601022977284511566381499575,422945496802387249948188697911152906371032314223616477969899766973,3083081097396925548819288383278282463464473723294309920970528244280102216055309504,769333010381129283250394741143054992927754280361739547,6302367041576151327328345069273280393347551834180370253177,10385831779219303918521697246168442,232515972465249891842895987843104256641462464762811648961695193168017498752432,3464762924773795538330584098565472616534448432538796636706603652793839,422945496753371337882369603656768245087459863872500805098319857151]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 3900465204579220977405261710566483235473244666479867041257594994535516899158251917220343191675105685367519465448953565964152178531093486431976205806215699227689224865926579718387177996667045957797756374838374736482661035657133176600863137497490464608593258063681132784308137683530981951256842897287637825009034557890096361836150558923242629315569866569025772050744428034209067701656614116559415490972275681868173344739692465449903006444999968218863198976604012603114312513876948930470625243359319561985056329054527329321559825938169640900756674024312506644406083402156644920848121812026253603185313682641297597756025262721581647164293428371244564447338484102334870367103801285292586031402178697757785715084892156578569432013669168738956968642244494816397258203294793766229771152341883081530778857340117818614394388370496549577977385101609756831631443496799497341681105988446229365110381016303170071766734784196197518503647084073367701051557679553324996766905768869158298950627001091573421555635939500365252766010889482180352976896527427178223533635728980587105807433503858561891914934822482340999174403557579843385462323093348431750962992993376360480490866275921061205775403696104440161786704978896769800810983845280249861092229233579160789021434371283693376906616926096780523505062881419115745478748790776693587020306563802349444532664530752140740559148479632369912039964662564933858726253792491624564050241292578867341695014835426362109689324818323013351384652348446952240994561628474045283961574353730310190330393674691011359167743208680012124892858881940037906609578492510535423224463103602571021015141646305828842071136560940433941161063753091753860206384923819519578892599330327899266087521180051116378239435230503587975108710902762618908110004163642940185409042201355997690993005988617862444530381693960430987419781411059386962997038520224885116764436377729411533860110285463507959657658834187374005420047418105036780999263688059374601550057219039244022870966004383959388890600267253946211018491164695233699410783505012050600369403889949858563631206662430238246978806186050223878643293316996394526643170422344222237963841473087632723444766826831813408006483874194505923835078097982189813489708318761465075935506622165964613084869301177071482450995937411063015041321795290220266864902433347197677529057142880973154104617644913127595871602225912172818626617350806312391212532255039466088264026653400488796943722769127704866294643044584942291478254347914502901583721110323534184678041840338807794321260215836075739536185413478566571480872474862653350195347367004643082315026886986118593447027764888380124303983483362707546469469703847760392082740384794774548025902538466654317033483231601675117594233702886936940186948619864482663718681794319625766530140155125697849600749798039510281519030945804663816668536147038667954956652612374549049117776)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [769331914254901285074260872714023485407956787409143310,769331914478082967613118993691902099531647227310556951,769331914254901285074260872714023485498044174998882212,51629137999004331044669393094424253076530999068225620149716919,51628475886090100734817394402885976773744195875682657779501012,28383337896202782876902992001196398310488217673793929412930387631509260287]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1057007584597961278833195316431610462335893244218757148523094287391374427673321889894149745478103539924565975143424138443548048382316114266063437577604088988970381833853881488058636008913895514920861369777041779916223432429947614006080331703711416297259256247080063570991898476801358976366186602066055693729738798760613849162227290517826420034825787003924311163464968769357902297939218860798623310344479084410858972641760933425644628847721226806266110520162413808190153607806388039896347857906221582828646329395776587100817940216814305984145380381367759707293003101185049508923792816712877515083991407489443767629644637956816493036051240483881633667187997490592744829450350462789005439554462919677045483346139060956665109727020950432746070439895687031048130864357523493517267780363899119094611505965641419907468827161584126838500663278030345479330026757250147365090966407807443088455023918182318119766004960061486111357297946395972070888521499588681386448922339255624841600000854783606503331018502111491492041462372771234521599177305692269187870887102887922240688905388120915211173106275014024786748152121979999878587423189611006813943519947002691795936293589991985058879093101561773127799601328958873976524076176073449893455982336839986660217665515969637438232574565423655150770836886720274801564521594431414045871912810227257815141266347519189254453043724125000247328470406561708838858097372491887741921184429424941556399962554570886321834000652468474944868383798134303439451995322554789126418275047926023764832718056679768125718524403159942466559118788191503824736542133353320007468902626247614788532211385180956667458474873563229113517354090917008004365066670569821648161823317201774833437214434285936251338320863569120159437243903749073933109869599203771169995109783025131350002177120068152609395983377371753628106223834887143695863290222412555472932019959676478916174346270229891590970996050973088745608021570096741399803819967618096612079522107786123578778090840131297459164026277867977428589795298945842747955469753708772504606657977417616801449757209209928370966567069246098863960625579624009391160545891651586699634419420922191411915179045374614066450229652749026905869184768980506293483066691746047727919518609574819366385094623733332471526422878079655130119630205946603346065927887634172149084829584127381388004583646976982817430819625779983488459286001108932289838108526664499164291435226231791757157040370250041580969242381735451309927241970498167884022250111748444668716188763008229370220516257594351441050491754998485371825396655814367833115218291527978430636050088136036061054928671841566676818503135559035556218755159860171576488154397661187937386541957178138694533019004604761264763508123211461645019469419926917897312734396719051751488279575416855687693954914237)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [93912587189319004525666610438723569996088475043931,6302292200999905462140459933543404112785790659851527309404,422944090069473636479350278414898463896978968777912888150103345258,232513542619161862134478386018401336796202545298196045435642390036634897139820,9168718792378057743943612610037869,93912810196770989831769265520283562977873637066890,422943688629288529507556914828376457883580032384416381458988845197,2476175087612057426159769208977,6302292200999905456695941575713597190244680029018640533752,430395450176852902573918459,28383391816097925106177809363963805703672822801155337450632184487176751360,51628377710591225545892763388366382005678882197255388621359361,232138551825811649395607810,2476177507677936498795610753285,769324241371305297832885499184706254245643198525786374,28383000808003157145993196181265474340750979424209747496688613467005012237,11463802731668520921367863776692276726823569681,93911471977828523387815785976390865780278251931923,3464764569475006532842333443968456967629799869080906443085380823992601,187009140609789564987623694764329151252671407060496711688708202491989023720963468213504291,31365000121594642547979365317225188211904117544446837054601979527619463466,5575665473702500919463666415551081361351428398,377268231530357265275383453802686776967361026212797129919365393309726875240752,769322779602059026542658874939599611165207449153489208,93911471977828523874712502233559959871270145149241,93911471977828523387865347105048053974448851044668,422939670597509117262506565794879483791711558018446511115762846014,769322778442371271569328805615795951838703030042151231,11463802731668520921364230652580678568659437888,51628377710591224965969905827495562050659254611629697456195905,93911472146627188519921027710277231372676980197700,769322778442371267581644818261048333199354838281275717,422944491803960752694733065120367261159712273952979502153759902022,28383337896201978623219199243637399080478107060899810101620549209474091335,11463802731668520921364230652580678568659339681,28383000808003156998837693605761881933129301081915278933367315495870974370,769322778442371268246258816153506269579194177313753562,6302364048420798073638504542155213669375545307358813407708,51628475886090100734811949885015004090768119024939443095521766,15603905006079333282409137941843836068574304466489647618276865316317223986333901834744,127827189972870635463671011178300741395313069231796255397035057524022703790308320974195199]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1439996800184398958113957895898175402195439944662880812479664999528783853014620199733257808648700961135240863655214814655856222259942569999576475484565700914867251013336058091053938907586077716178767000437661313207040970709896652549490611110403854605934028461805414097594160373449259560162017571058292923764029259049291392609178832413574719178864515353929844128371676893774676605044444705041845030767805727839084873371590858913541879474138204870810767116488221426015200694124377936144145922200760816930141408271265535058061384737533390844798789670244788090350299690474473424263015679582015796645818320672498389413857060709995730454273966321364952701712232850730019402026982060791668748161027908529568755174317441387819663680095512792556648495879966369657023984406402841102341470071562061037136002812959722009709954301237432921461886140926854696214990422136061857869276828243660937775662834785863664001546891753830556252072786294516434692565059055185416835544766343897306728501454238045100846079568589176883873191045386481537169232355729073582001739224683942915000648435421023063554571311202510428837888187020844356949966247862696975849330189406825607024065317060475276662146852142281443032961544993859612135146813475157456611009282889114191052758486389250199367700965677895354346555192616498107859181928749578145031516731129580204674639467183366008947865837760809123209077528728075659383718070404051271715852820240173443603458740749556844354428505616653358667847328272319967132562321047866089821181618022193755524768079766505189493125669397901958020957382178413354655860559730338304542309158407515414016956974977981221075424220186360419703980988908236746927613887503845628740654772886279793902706190696414767599948410814305373377692742479514226949698970663603075897599905108025222117931988201258025034667722052269528157109193544133664321590100206625216147075840103609762166404104884584956246168241658843965551887475250577547839104613365524900582137043350000554500791173414475407088287060093204817591771234164106310524322671627600683217175979707125712813109250568228999779439583498743765741272521159637690205734307517846052782498202698429020571876368063548928993664444974201797767566285813313010803493548364421769168063957159509548496425270374497152852832210430624127340921160742592807070756957054277595868231525372405908900173164100736551424284727957197834783672510850457437489122855350139912221472288010975677523087423198151488037658313993821217558634533534256762104698339734270417304642971156219159301027198397738663089368604348519790732301089754880823491210472204088686470322361940062337366452919062897097333437704699341043069357908360881719267923259132112134116618107720517502995916319398684652092156309605948810356198296796811034949324568314070657501521148258515972678707315637833452004794117748508605064822852925084018720533686898907818716401734115338814008688682215467728186999832343454905827367462276287962730082258640444319084531077752457279984791296765658629388462335040048794661823804011178647417846669812188028)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [769322778442371269575486920929140921580980594571397799,37340155633507913845418,31436639010990706182827,93911471977828523955842140643738450196455377783469,302267762167716857762138798,2971192717808579287289848711855,3644650234838746474654217849520,34156845569445014745286324091767473,31365000121594642547979365317225188215229215774869491903903894102472018611,769332645496510575446945444472471454211435563450813108,93912497986338210403045284020227745900812553341622,769333376960953087251384486844030797077692959608457911,769322778442414829706704705779631904539871739473480376,422944894078047947956144957627514858042939939853391453785387616954,310730538016849450333948603,6302352075800232536201996891830942551301936158567799638718,422945496262933849767143236739972832051038608194346157104938011329,93911471977828523387815777506531340761003155966786,93911471977828523387815777505940918834456888724291,769322778442371263592986988043240747822341261339577156,93911471977828523387815794438871585068283965393733,769322778442371263592986849374608221381030844195326791,769322778442371263592986849328668007091879628902026057,769322778442371263592986849328668007091879628902288202,769322778442371263592986849333504743514133452255120203,769322778442371263592986849374613534745916405842365260,769322778442371263592986849367354666463343068073282382,57052602863395154687131008026381299662486188268751598624590671,76737593905567785562520043658777832814148901613870992177154896,93911471977828523387815794438871585068283965393745,422939670205163314921225468554129441722253253769717895308407294802,63078620529366368220413365873391034142812468592056082621188947,422939670205163314921225550233200240839995863254004710892507155284,3464721778320697875834679707510378369075216291598413453852884467632981,28383000808003156998837693605895724517274564275601401374296557201488759638,516740059376569288461626293234819351697919742263365542270064446295,10127499856820235947295550142258603186464173774681194220376,82964478827071372880245146765382477303514511562181746094623577,51628377710591224965969915135012684851271950476845283714452314,9367382068550755073549810016930742645088552006086146050907,472311436328896725323442125309759708390610943022414406350397164380,63078620529366368220413365873796682334885501946476438150368093,51628377710591224965969915799951201274413114732208257525271390,7700026920088667995655928451252483216466600643816416168800,7700026920088667995655928451391196574082702874325736344417,939944692393636229938467828522031494935018711506930530,63078620529366368220413365873147645229986647832208157669509987,628634369274411299328164197652708006453121879883816485739881220964,6302292200999905391353749406129478124617144419158019984229,3464721778320697875834679707510378369075216289180561814612626706680679,51628377710591224965969905825467271560601339244241856785599336,272320717847934368957739982128463929445057858444733289471437687905906049600361,51628377710591224965969915799951201274413114678149664538938218,4745373553088717767176315880865680222134987942655407439632697241029483,28383000808003156998837696163925019599464172148011352157693643282810162028,6302292200999905391353748270185729273010554195026260183917,318456628403427540571819046470055136343754667806387100354284590920421799381871,82964478827071372880245146766518569579788113183195442546396016,3828735366405596014157637367825340357898451848687358038891842666810225,422939670205163314921225533896988172643379785266215929047660940150,11463802731668520921364230652688780354758560666,6302307178469086280768735082817587957793921730293121076123,1904774467368231528494185947418036019374926152767725735652772533314712470161902496,3464764571885462654057923264371802576655585420227181043827656390790049,142250049332908767193639292428101898954831466745723435848060693638017224209192929726712741,51628377758484999665833321020207307654032598241675684315843495,11463802731668521040220987880465314779711851432,6302292200999905391353749487318552176188479295319488383920,1904750941136227919186572433314093512712775049235106420610136215986667783923190776,7945622208598970842385344785155081392821407741170865539279666347089486955141906811575004273163059140936420351]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 206060149389957395423105912758483541035740057321225983032709280991028314929630516915364780384419499348181916144222737741262917021411978419302726217771050564714359341360567683630820196589351121542974664129418936406082221540738442402396988633693693783231722948772737134825054749351942015687613035125159464209027742110704827958139385138737360869454919219633602750309493214281549678087964706642873272851363891121344357325041560001970743909951319090551293351826479766056416799001585187456612490094456241649088631156424605457108373407663609081348311584604220020456545515929869729223938355204883027145321792820780490933881885317881929343376586554517405897640692646157264657533226709333914418799232391510476066995792934203434424974021447644290807848461515816161711180367324322661022369324039203413047415051042259860569038096093816326952821621355034189654764717107351662772489553806500451966472559116330903885419804828239623402857095997434708400044620708482536401761664203148375592937350664005529946997087890214399637092313785176021020026410891272474663460675397548758453317425188548978707389340136243698764754655268954582013860029067992225719432887664337306533451425705048363683643284993759386894729466926206722372478743774898606507711603601399286609736482407604961872771899265690398133987474350741518518798825161900660150963362805838058217775693763845835991776036013947687126004776082290531537521401176595711499818398082523363430042163190856575211905642881025015902386078994983185153839064493786710153523749458506135166945736378341893660591633790875232843190477457789790800420282128428648122342325046698275689919930437159945114290222515668721479362089235008038981179292337868708154490697619243850230835493090914290053823732679380238108247874291893481275374072335195942855078201315180693061138997307905080136921690140606778520030950464962042881966964730976941968475197033402860618130177084656353491466226638204077771069843034255617511129260007691413256862544362975184469514875139716430896811290212264480134892901706858617759785397581183689232406615293126277060976097990769943753809978623634166474101733875458661008671073570494899026109680136563513628191894188762698216369014151015702370862759379995225187300450701458635935020151960041766437710336975324965853237837677188403336265562511718058495875154152605102277921214220317384534889901268185274959943706971677292722000550404825083976276397759013670907343052778048767950523925408225137958883437763184298904646183171129254399174301096816470084758496875553932601361406463188354849085169627929445696201940444746506288873487592904524975072486548003231608891018714193500831535351692002256047984449356626055101909411090984842681884347190526193402291841705326082037601868208957651725602432365704188702454522866338786845490297054480274996655165149504028757141160186698512962226935296558150037345948954521915655191441148521744349450026111983658736322423219652298369088943939908768261060253165026702738672354333302045580300093504875592242239600940005853694085939321461360457007095624684509900175485431641727284169036934187675223525298924818753147872278199695600920437050133078202409863389521864719675070945104640870783006243104665)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [209388686248229964436971327686788561942487114689280607022663066017357016446220183945268260,51629064364377793236139004008144016221322474717376041007762480,467374922656933107196977217752115606844998838125885295848021609524,51629064436225214128750494076329878920539570657106222981467193,63078620529366368220484152583837031243999816894739803397868983,6302352075800321739182792069127655157927780770855647104495,3464754694839817204249721749319743407017671190492634025632264174358013,275663423106899411991973374,3464721778320697875834679662843547110532725098378071188408771085258239]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1088995801995372583802466673348608435777714332882320189105061466493859960241860066859745676452248508598554174139043478225323528018097989635575020941211303150527363443704349761003575863860600823191890605208456063074720431031037525856683456182486553918587674314486947385111625082729610886543116220989036194248587775470730493339640711237865886111886319158535411995208622994574553151305802784901604254569743751309115925509993048712212825764569734850361171246188853885365204107133959619215422294193641783935443060315004389610926235263958314577092609237164543537593717432283648642869580177924230760866328340927357952835442795596762033906696204343091132041506558023680947927510657875166799470952520239433463904396427934346417054506261169565326522419332443790116575667370183813928534045845506192442101703960656221771849550505020466484890206222142740343363098703165033965189681396229836052077436101188257751659424283778189858158320083858593281105532481532974943705402597239547964286762000511105672074698278538368128957011283258520329628113882396289698281457918834690827704146857849746364425969193261626569677262397475932758717217940775280595018014582624617429783019523785414696086351640625346443147777372090392859401156176894960425038579849943492914168135947776886675473889124083518232925980586732929796523582971003727366799528521312391567471133582888661830996261512662053139591102995739485175883843474049420035036630512674532633754326274602132762450539805365908751052563488469331317221320698486751691788523780456365768675052046571051717207629673091402987107568794099618525492755623112785149434820871009437602948052276354769414351519589983503246646883757919729761414958179205690074282821630651487708723740279651372313396061150243201314284256785563250527185726223817593940305492226274606320160958400121399539720536287373608263486740699881870466016800273154725616084857089860485857033119709050130214347112218865652101202657367168280810088206682280254208468414885849835543170263676972929998661875347155395158267913360126947248706848201712580115541187973870142471953290282240445904024593141722975699531562978132081610450826116689896833349033260366349390624458807143460798286900626047827346451333079348162033483149961378552574118526138069854668589313628375609283554244595162405129925490386311083554457042304013319015945261634673115873048211937733683886766276903161331580765862844808562470010485549039887950629793685753388346648489363020128654277885754396045050653896484726563599575615734408729514146937868571962225067883818854705707743937597446471903141591464957030852055686514055248088134844856424718207946073106495911918415744915491461030224226607111756598429951728173284869420006333662498286398865361783813637378318709602403986960004481103117271190180846424226926190619483379489260520582982823928690819220724)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1399389981893129995283719562082602364358614]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 471 s31 19968 (Replay.Compact.unpack 471 19968 1321515807163103389587029129172707211754064285178909457927244942018069273796671073067088505722628367228957808822029451185431440197493652487066654788608370453910247544361652689047360154307758066175403634694097606623926963894290676871579785686172797497455096059111678528332366200455338176602631884737075447152613734212631153002269767548395555806606008432473998593357862625210535142307142514015468926703881283551322285624273860865905705804771810258445993675040702958741205613863007809038260347932402778624422874868761247189183048309514805119686589125308956161960129985893929902228641855352900670824397193374362824361258999861172138534521689654565498609762570591225176567487405298447263161941428904924249039774117052693245977656491465698001174173729313143062492139874469545184252304846597257515755724805086924595268628898027671715067195624809531941102737627550696204781687558595087289941685924356382259934822468885375497860064556906079211120233071520096660536813604932861032103501309930725687720655440821390568665675805833608722593836865360905020230302864793196480863789967413306424607103272192504247959414270945875966512907275129838516828426406474548441266877894101983137535667419072344030445888638566805989840840184462410749385643918940445083112357071104957925378758413822194374449353794995212712049940929279581519632456858311307094368751472794190523566298557423789070086542431456769586846704811570168594024276081114882260624399051652101687463300026621313542777341413638481168991048118866527550015714234733841100166693899565237831937096527922850235537713760091182338562720240342974176351090158382007547696653102417579637110177247761541023033384738419503345556992752361322530726422776020757117072013507010434498594265153154831804097722823053601750025649957303569767600461280359563035110359234922152358575505340071444317306645869204202916588309793199312807577530680356213222481186841134056307708167402492247006480663650614790444451967854694202954161920808079713180669474131379339107338926941879610244627291555240756515398863080621461393961379506104699969546360722867192259743162453683602408301418604620083653762931329784901457051160151502088782736413554886952943563772439334494603219243829020956460226988447274101645996517068007529388678060740505845862402404255660471479045417531904891240086447865218640807961316740375763895247487709213000163356087562856406190160170078338385248264667598281364169958508105461509966318499050223079130541924426462315017233945573308554877866289996467814039328100011887323998008087769423509325672173421640898682174650320498064)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971885992201677306595081467905938096104635547560968192 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20438
  rw [show get s32 20438 = 231584178501592337520581971885992201677306595081467905938096104635547560968192 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520581971885992201677306595081467905938096104635547560968192 : Nat).testBit i → i=45 ∨ i=52 ∨ i=59 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971885992201677306595081467905938096104635547560968192 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971885992201677306595081467905938096104635547560968192 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971885992201677306595081467905938096104635547560968192 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=59 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
