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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 7379382255801213173892) (leaf 41232558546947)))))) (.fork (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 24740957888517)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 95117487743109)))) (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 18143082831885))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 88520417992841) (leaf 97317584773263)))) (.fork (.fork (leaf 97317584773257) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 116008611373187))))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (.fork (leaf 46730922074131) (leaf 46731190509587)))) (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46731190509573) (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140563) (leaf 47830433718291)) (.fork (leaf 47830836387863) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (.fork (leaf 118209782145171) (leaf 118209782210711)))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 31337759301653) (leaf 48932092846089))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))) (.fork (.fork (leaf 119307280507017) (leaf 88520954912905)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50031738724379) (.fork (leaf 32437673615379) (leaf 50031738740763))))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (.fork (leaf 6862900449933387776138) (leaf 8043618171440365453450)))) (.fork (.fork (leaf 8043618172539877081226) (leaf 18143888236557)) (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 51129237069837)))))) (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 51129237020685)) (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 52229017165839))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 52228882882575)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 88521357582479)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122606352326807) (leaf 87421577519247)) (.fork (leaf 122606218076311) (leaf 122606218043535))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 18144022470673)))) (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (.fork (leaf 53328528793625) (leaf 35736342749201)))))) (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241)))) (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (.fork (leaf 8265006124671624773784) (leaf 8265006124671624773776)))) (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 28040029822979)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 124805778268291) (leaf 98417767637123)) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528357404707) (leaf 55528357404677)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 1368103)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 96218610196643) (leaf 100616656707747)))) (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467))))) (.fork (.fork (.fork (leaf 127005875364007) (leaf 1384489)) (.fork (leaf 97318121824421) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (leaf 97318121824393)) (.fork (leaf 128104984289447) (.fork (leaf 128104447402121) (leaf 97318121808009)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101716168319113) (leaf 128105521160329)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875))))) (.fork (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 32438613270563) (leaf 58826892337187)))) (.fork (.fork (leaf 58827831877675) (leaf 58827831894059)) (.fork (leaf 58827831861283) (.fork (leaf 96218878664867) (leaf 102816082665643)))))) (.fork (.fork (.fork (.fork (leaf 102816082649251) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (.fork (leaf 8633913990596238000266) (leaf 8633913991695749628042)))) (.fork (.fork (leaf 1417261) (leaf 26941055131685)) (.fork (leaf 26941055131661) (.fork (leaf 59926672416811) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59926403964941) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915728511147) (leaf 130304007577771)) (.fork (leaf 130304812884139) (.fork (leaf 130304812916909) (leaf 130304812884109)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707655931444491223180) (leaf 1433647)) (.fork (leaf 26941189349391) (leaf 61026184060971))) (.fork (.fork (leaf 61026049810447) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 97318524510375) (leaf 97318524510351)) (.fork (leaf 105015240155303) (.fork (leaf 131403519221927) (leaf 105015240155279)))) (.fork (.fork (leaf 131404458762415) (leaf 96218744414351)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 7010555477762724118670)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 97318390276241) (.fork (leaf 132503030833321) (leaf 132503030800529)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 133602810945683))))) (.fork (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (leaf 103915996995733) (leaf 99517816152213)) (.fork (leaf 103916265447589) (.fork (leaf 103916265447573) (leaf 101716973625493)))))) (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 134702859460757)) (.fork (leaf 134702322458773) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191))))) (.fork (.fork (.fork (leaf 105015642742935) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (.fork (leaf 35737953558553) (leaf 66524816023607)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432))) (.fork (.fork (leaf 94300641436780481776877608) (leaf 94300641405253634983526424)) (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 105016045559963) (leaf 103916399583387)))) (.fork (.fork (leaf 105015911211163) (leaf 102816351084699)) (.fork (leaf 9224227824150620029098) (.fork (leaf 9224227824150620029082) (leaf 9224218816401005428890))))) (.fork (.fork (.fork (leaf 9224227823600260169882) (leaf 1548349)) (.fork (leaf 35738222026797) (.fork (leaf 35738222026781) (leaf 68723839311931)))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 68723570745373)) (.fork (leaf 103916399665325) (leaf 139100906021045))) (.fork (.fork (leaf 139100905971885) (leaf 9298023808194401632412)) (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 35738356244511))))) (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576148511)))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 105015911309487)))))) (.fork (.fork (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866527) (leaf 105015642808479)))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 9371810785588751483038) (.fork (leaf 35738222010417) (leaf 35738222010401))))) (.fork (.fork (.fork (leaf 70922862567481) (leaf 35738221944865)) (.fork (leaf 70922862567473) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125907840344261) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670172895966150788)) (.fork (leaf 70) (.fork (leaf 198) (leaf 4899528711)))))) (.fork (.fork (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 14430052551)))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063))))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259987013)))) (.fork (.fork (leaf 48933703852103) (leaf 57730333745223)) (.fork (leaf 57729259986953) (.fork (leaf 99135754527527676485861384) (leaf 114912455614661)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 7181393995) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987)))))) (.fork (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (leaf 44535388921925) (leaf 44535388921869)) (.fork (leaf 51132458688581) (.fork (leaf 42336231399437) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62127843418129) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 8855446076609906966728) (leaf 1728595)))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (leaf 51133264076869) (leaf 51132995510293)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 119311307530389) (.fork (leaf 121510330785989) (leaf 117112149942421)))) (.fork (.fork (leaf 119311307415701) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133)))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 68725987057693)))) (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 105181121531399715726983244) (.fork (leaf 105181121517887267174711324) (leaf 139103053766869)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (.fork (leaf 9298167940976408625308) (leaf 1826911)))) (.fork (.fork (leaf 53332690034775) (leaf 69825498701915)) (.fork (leaf 53332690034719) (.fork (leaf 69825498701911) (leaf 53332690001951))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332689952801) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 1859683)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606166782115) (leaf 8634112179769926238370)))) (.fork (.fork (leaf 1876069) (leaf 57731139018789)) (.fork (leaf 107598678076773038304280644) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)))))) (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 125909316706469) (.fork (leaf 130307766132901) (leaf 9003074085041039229124)))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 61029808136231)) (.fork (leaf 131407277777095) (.fork (leaf 135805324288199) (leaf 128108608413863)))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 132506789404901))))) (.fork (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803241)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 9150666052579048063176) (.fork (leaf 1925227) (leaf 59930564976683)))) (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (.fork (leaf 138004616011979) (leaf 130307900137643))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 131407411765419)) (.fork (leaf 129207851638955) (.fork (leaf 1941613) (leaf 62129722712165)))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 59930565189677) (.fork (leaf 68727060930661) (leaf 62129722662989)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613))) (.fork (.fork (leaf 59930162339885) (leaf 132507057873125)) (.fork (leaf 139104127639781) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 9298240007368016167084)))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827)))))) (.fork (.fork (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856946225)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926084202601) (leaf 62129856913489)) (.fork (leaf 62129856913457) (leaf 62129722695761))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))))) (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 141303419363537) (leaf 141303419363505)))) (.fork (.fork (leaf 141303419347121) (leaf 8892402629997261095088)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))) (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (.fork (leaf 139104933028083) (leaf 136905641320677)))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 141303956300009) (leaf 141303956185305)) (.fork (leaf 141303956185273) (.fork (leaf 9187586568371679461560) (leaf 2056315)))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235)))))) (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (.fork (leaf 67627683373115) (leaf 140204713140467)))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179))))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018534075)) (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224768189) (leaf 141304224653501)) (.fork (leaf 141304224522429) (leaf 139104127525053))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (.fork (leaf 141304358985967) (leaf 141304358985951)))) (.fork (.fork (leaf 141304358985919) (leaf 141304358953199)) (.fork (leaf 141304358953183) (.fork (leaf 141304358953151) (leaf 141304358887647)))))) (.fork (.fork (.fork (.fork (leaf 141304358887615) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841377) (leaf 70927023841345)) (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 141304359002361))) (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 141304224751857) (.fork (leaf 9482770506747171700960) (leaf 9482770506747171700928))))) (.fork (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482770504547611443392) (.fork (leaf 9482761497348356702400) (leaf 3162371)))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619)))))) (.fork (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3178761) (leaf 3260681)) (.fork (leaf 3326217) (.fork (leaf 3162383) (leaf 3211535)))) (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3408145) (.fork (leaf 3457297) (leaf 3358995)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178773) (leaf 3195157)) (.fork (leaf 3277077) (leaf 3211543))) (.fork (.fork (leaf 3277079) (leaf 3375385)) (.fork (leaf 3408153) (.fork (leaf 3424537) (leaf 3490073))))) (.fork (.fork (.fork (leaf 3522841) (leaf 3375389)) (.fork (leaf 3391773) (.fork (leaf 3440925) (leaf 3490077)))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (.fork (leaf 3490079) (leaf 3522847)))))) (.fork (.fork (.fork (.fork (leaf 3178789) (leaf 3309861)) (.fork (leaf 3211559) (.fork (leaf 3309863) (leaf 3375405)))) (.fork (.fork (leaf 3391789) (leaf 3457325)) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3522863) (leaf 3178809)) (.fork (leaf 3211577) (.fork (leaf 3277113) (leaf 3359035)))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (.fork (leaf 3506491) (leaf 3522875)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (.fork (leaf 3547567) (leaf 3178821))))) (.fork (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (leaf 3342663) (leaf 3490121)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))))) (.fork (.fork (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3211601) (.fork (leaf 3244369) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (leaf 3539285)) (.fork (leaf 3424599) (.fork (leaf 3359067) (leaf 3391835))))) (.fork (.fork (.fork (leaf 3178845) (leaf 3195229)) (.fork (leaf 3277149) (.fork (leaf 3244383) (leaf 3318163)))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3473761) (.fork (leaf 3490145) (leaf 3514795)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3539301) (leaf 3391851))) (.fork (.fork (leaf 3457387) (leaf 3539307)) (.fork (leaf 3211631) (.fork (leaf 3285391) (leaf 3342703))))) (.fork (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023)))) (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1138823) (leaf 9663807495))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10469212167) (leaf 10470088732))))) (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12080021511)))) (.fork (.fork (leaf 12080701492) (leaf 12885426183)) (.fork (leaf 12886007872) (.fork (leaf 1695751) (leaf 1105999)))))) (.fork (.fork (.fork (.fork (leaf 1695879) (leaf 14228185172)) (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301927012)))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655))))) (.fork (.fork (.fork (leaf 17046757502) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10469212171)))) (.fork (.fork (leaf 10470121500) (leaf 10603446283)) (.fork (leaf 10604339230) (.fork (leaf 11677319179) (leaf 11678081070)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14228217940) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (.fork (leaf 85771570872336) (leaf 86871082516496)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 105562780467216) (.fork (leaf 9664323600) (leaf 13892714512)))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176))))) (.fork (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 105563317338136)))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 86871887822876))) (.fork (.fork (leaf 95667980976156) (leaf 98966515908636)) (.fork (leaf 105563585773596) (.fork (leaf 10469629980) (leaf 13892812828))))) (.fork (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (.fork (leaf 136349911810076) (leaf 138548935098396)))) (.fork (.fork (leaf 139648446742556) (leaf 95668115193886)) (.fork (leaf 98966650126366) (.fork (leaf 105563719991326) (leaf 10603847710)))))) (.fork (.fork (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 136350046027806)))) (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677589550))))) (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (.fork (leaf 125356003328046) (leaf 136351119769646)))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 105565196386356) (.fork (leaf 12080242740) (leaf 13893009460)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (leaf 12885549120)) (.fork (leaf 13893107776) (.fork (leaf 116561118134336) (leaf 123158187999296))))) (.fork (.fork (.fork (leaf 125357211287616) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 14228774996)))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16643981391)))))) (.fork (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 11] (by decide)),⟨(m.upC 3 0 [1, 7, 35] (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 21, 37] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [6, 3, 15] (by decide)),(m.upC 7 1 [6, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)),(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 9, 3] (by decide)),⟨(m.upC 11 0 [10, 9, 27] (by decide)),(m.upC 11 0 [3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 29, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 24, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.upC 19 1 [27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 5] (by decide)),⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 6] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 30] (by decide)),⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [24, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 31, 11] (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)),(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.upC 31 0 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.sepC 40 (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 55 0 [54, 51, 63] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 61 1 [60, 63, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.upC 61 1 [53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 46] (by decide)),⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [61, 59, 55] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 3 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 27 0 (by decide))⟩,⟨(m.bitC 27 1 (by decide)),⟨(m.bitC 27 3 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 35 4 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.bitC 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 45 1 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),(m.bitC 52 1 (by decide))⟩⟩,⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩,⟨(m.pairC 2 1 31 0 (by decide)),⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩,⟨(m.pairC 13 0 31 0 (by decide)),⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),⟨(m.pairC 31 0 41 0 (by decide)),(m.pairC 31 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,81366276542479,151735020720144,46182978195473,81367350284306,151736094461971,81369497767956,151738241945621,310099059052566,327691245096983,362875617185816,433244361363481,327692318838810,362876690927643,362878838411292,433247582588957,433251877556254,59379265671201,332092513292322,340888606314531,464033908625445,464034445496358,85771840229415,94567933251624,112160119296041,217713235562538,367281180872747,376077273894956,376077810765869,499223113076782,393671070552111,499224186818608,19596021809,23354118194,27649085491,55572729909,57720213558,62015180855,53959954488,57720410169,62015377466,62015639611,62013018172,178140481753150,230917039886399,195734815412288,230921334984769,230917037920322,459649822396483,477242008440900,442056560644166,477244156055623,459649820430408,512430675628105,477242006474826,512426378563659,28725579852,398961164933269543421546574,55572861007,58794086480,63089053777,55033827410,58794152019,63089119316,63089512533,63086891094,34536232497912903700568,178141555495001,178141553659994,204529834561627,169343313154140,204529832726621,459650896138334,459650894303327,486039175204960,521223547293793,450852653797474,521223545458787,21745864805,25503961191,29798928489,21206896747,56109797485,59867893871,64162861169,55570829427,32174977212080062009460,208931102888053,208930563919990,477245766996087,490440443531384,543217001664633,477245765030010,490439906529403,472846644777084,490439904563325,543216462696574,208932176760959,204533591281792,208931637792897,490441517404290,486042931925123,34536448719079703908484,244119770468485,244119231500422,525629111111815,543221297156232,512434432610441,525628574109834,543222907768971,525628572143756,239722258862221,244120305373326,525630184984719,552018464051344,521231599505553,525629647851666,525629646016659,516831405510804,31947657365,33021399190,31410196631,31409672344,31408623769,33021464730,31947067547,31946543260,31945494685,33020809374,33020285087,33019236512,26577834145,26576785570,22281818275,66311590052,67385331877,65774129318,65773605031,65772556456,67385397417,66311000234,66310475947,66309427372,67384742061,67384217774,67383169199,60941766832,60940718257,56645750962,302267762492004626020765875,274910391472308,266113224183989,266113223659702,274909317206199,274909316681912,257312835670201,556419732115642,547622564827323,547622564303036,547622563254461,556418657849534,556418657325247,556418656276672,538822176313537,538822175264962,538817880297667,279308438048964,266113761120453,266113760596166,279307900653767,279307900129480,560817778692297,547623101763786,547623101239499,547623100190924,560817241297101,560817240772814,560817239724239,543220758712528,543216463745233,279309511921874,274910928015571,274910927491284,274910926442709,279308974526678,279308974002391,279308972953816,270508584964313,270504289997018,560818852565211,556420268658908,556420268134621,556420267086046,560818315170015,560818314645728,560818313597153,552013630640354,4107749085576597732,379611858025047785011482854,25962752060549764298613802255945960,25962752060549764190503218990452970,3723878398533908715133967536364,275657520292919820109484269,2416744297419774144179768430830,295012731564574974149791984,162181069680248262223061613017412342006,25962752021863400147132925538177271,25962752021863252519119547878772984,295005647204103767823323390,218841991844292096164040963,251482546378130106297258245,30506011840789485172599468301488390,311907879299243541086212360,23909610725211147211017,2416152843,4026765581,6174249230,10469216527,36780085521,38390698259,40538181909,44833149207,3490025753,4026896667,7248122141,11543089439,37853958433,38390829347,41612054821,45907022119,129757137703208,129756063437097,129756062912810,402469848453419,411265941475628,398071264547117,398071264022830,411266478346543,402469311058224,402469310533937,411265404080434,411265403556147,391704363136410020340699444,391706724319651455163306293,31289353326164871090486,33650536567599693697335,33650680691583862575416,394124871286943072905269561,33945864629959086248250,191337842970939,200133935993148,186939257491773,472847183614270,481643276636479,468448598135104,481643813507393,472846644646210,226526510551363,235322603573572,222127925072197,508035851194694,516831944216903,503637265715528,508035312226633,25962752060549764190503219527389515,25962752060549764262585005237047629,110874169679,86178107728,26714110299565811962194,2476177510334501902959153615187,37635807919851809476949,379619974628471217820340567,257527913381994995692802393,2079965361398734984301899256155,276870726549865660946780509,3179184782133857213496648733024,111947911522,102821106019,110876397924,20203726429766389912307142815322474,295012141304800008190693739,114094936428,4209126706414113260082641113453,29856974723800339790458176694391150,473913975381508598435877231,2476177510334555939557612818800,494455678061052546466845042,23041778044314926414897535674814837,3723878398829110705291095970166,22068380863841420033864592079065463,158197117715687752731464747466059223418,295012731600610359648588156,2139382855178826834701491671421,2476177510334592010144664064382,116241895807,102822875520,116243075460,3733781910583041524623104545158,301056917940763964056211848,2416744296976998214624686018954,3793203039553154290014651683211,5709682305685905030576451060872606052309701004,291385511383846930658562446,36750364204313750999440,461828554846805749273661842,295010370147117758516138388,20852832866560408377498278493196693,278084965896596592349352343,19797493857452180284986300823703964,31288614639056880046494,102286266784,113023685025,102284235170,2436495720376259463441191375267,297423793991242605182685604,28042366043830084112806,229723062631056051436032423,301057360662582140735721899,30550979072081988686254,102284431791,3773395991840173693419877044656,30551231273664879989171,15416443854579744614076152982016436,110337495477,3119763651097492908273139454390,696979375635865440794415236090395668844983,478750269027835068952154552,484784271504135513069195706,102285480380,3819501137640591806,696981373615926277934134157719443315626431,295004909280271238586569154,301050571450086497807700419,308304126367774272855937476,2525627403204806843238224007621,113022505414,27747218134252147839432,3783299521305122794240196153801,308303240906006947791933900,470287788290532664729211342,1812554594516146522516192956881,105505984978,470277161668759962972721619,67797605706495997883648211980384342487,301058836672367999631790552,680645826161727554313344698854611398824411,1881890119114936044387171766748,83086648552810605844948581005076337118,696981374102704108421036125896660724355552,27009186215327559356897,105505788386,3723877189608053071708579172836,102823268837,461828407236833154376339943,10304702164991478401066422056653290,111948763627,302259497323744320362975724,301056475002715806500065774,111412810223,102286004720,3773395998924588214412358717937,37192671763905632932339,111950074356,3793203041324257920268678074870,3525797111177821447951515521527,114095002104,3723878399419406515654096589305,2357267556681259363553881133562,2047355393945470920760930093974587531530749,101211345406,4268572015819476077871829357055]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1833683388714286972625377553243478974761941123418637085654634316134380297360177338122716694181259543029797174218926985171874807407812757778587308679324030174459293348974913012380626172710457042547921753063086467096819578069703555235294335537346458137992697677297631848297715531788733016275784449136496771061640251683670248976001087950595995361352032382390895471911993911646819596949729951957216710953374215976462170428571923372600465726553939871463842236178835035019421642820076270418895134627901484556399460013123658893887804031981760525676132583559985605542276608833705269190538869532949861769926583900360622266951814777156515529269614670793396141963590372154183889332575577129557036216799245850920545053054029148127175254011804367136261370891705566856252480678553667913543489411668293363124501253116352500043806911061604099034696275842357364540132569470150305032528042377773996399030205371664726652253496357788466718458477338381731198723564149854361194226198089423481936339398936830556835381960181110963626384871189783218955189825411435884039664065925295371024840359911775072732743943906553204400667354070343509059273892310241700091773940715341115562431048289582869571138391040074469856277343303174392842023390487406427181043445689121313241077238661345598063359202714065199245638059045602491358338203762968728681935378469204890055742534240976155419025969320348411238575782080739257528871249911714418213648419093933157956257160599936536753949893961335565086176495743128805048399023267067449860152236234879452943554035721773916419761576935594995263525547611209642304904653515019236538976847311093657763855914416595149736044404692878744556515486910270351116790866002228029595658174646523493002890619985300280153514962725230648695321362747892616722063115147889009643944455961442447644445295215844302542413552712115989004207120415710157188998990801151254329742454345211210365723364185453760291570112111106755851918793409117670054503527854316618552473661665804149076982531935270155363239363024133523640584649325758853458713982216440197778978226404038921624571262664241769408846202115660311917570080767420928690208655014157040546035065223942061036482320568742471754428558359080243954479103607040064272347035338025876875603970624263279385984100207148517360185688183634656520163544437759087779224996498921676901701292117081880518389069160591705607981936383714346085751249374624507326385309154218632967356399733351526087282740332986350331245529402090811142658389310663697985915160018837331041432325049028392220491405347961642553821373338369019049395522791676348311922297936842114240270295831470258291373755040965476464343697789597852275238182614582840820013307327992672946936890330476309152951898073016273708895639465691144363791255562326432839559650643309566186621443750934203046154125379844457307171395646987020994628634712459888247111378010545777083322298924592728660225141278228705376413443482287747247776836039278875100850164849867470655477271983636951106669300379206754676696448977898549926617621720751152244411968879766668787688295248118792631460162684149467122675524691373763209988741916360576675557932622212836446708327464900488438308586222932554429301603243609830901909015961990564433412963470774149561173502333844973337794678326683768498783896768856395438940045261814367148521504502428461280223255476638335439750815764063135060040678536023279099289701473847683770839449368608519298954242898511541158746241953510210356552710183559795234746153871705716182166369153198419236977917077486879774695097559222542838438915199307793569831507105506372310673846979057437387937650600538274476433383146370280172305441791219752201677171327632305433909103592718714713050698515816201533754351281673318293105544036948437550788993684628934079013560354660523515357939058433429112744005165938269588215761171405866902588202562992927699183366590676481403090233394020684051226100088303877078705181748857112946408107583682473913524424136053936353441793495721372120976927510917984896251927746596872812937231179652236270808365724111269095048913670632506804801480397203580960195385768518483241581668862548284308043125889014695433391158911181965197913133058419723068473550426678697162507563140417974615201236758286779978077129939731603194491162339549038049023597593435960572375696657069111870904065322659185787631603376500281701661280697978059497776681340483252676800534069198498186657794)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [46773449806549502104435078530350984275945695023619,2515715418195150098764623778310,2079960525695456527984223687175,302259054529800367040696842,297430878405763610013012493,2357267557714277038278685790736,3169281252668854067275066937873,2436495720376259463441191571986,2466273982050450724810612576787,36749283289814641971734,308303240906033336071000599,37634654943360616010265,1822452069906183584195434549786,1733320387077744297390018794011,295011697718145550341771804,696981374102783336584288512231770889916958,2495908377567178661045159596576,37192671561568915329570,37488324078818037895719,37193104116044647141932,25962752060549764298607202233389614,24339961177118580614636569025352239,25475914766626949163754738743677490,23041728504950476403144989771960884,696982703330798953933988280747377105998393,30830530399284500837764638853993018,3109780340941191454815375233595,208705590738214787542045619528221495869,308312391481982579375968830,99062551103,30550618766499480900161,301058836456188620449813060,2357267557714295065874019062341,4594126867935236684,250271259014801328384217678,3773395991840173693417729036879,70456386216624323759461067773664432723,250275686881884169804550744,23041728506159402222755218484400729,111946928730,86177124955,250274653846443566719308380,30551231273631593894500,115170382437,94768239206,2436495720376259463445487063655,297423351269384840449135209,461828554846790351815905899,3367340786149004507199608328812,37635916008439206875760,30992789678531565930422283925426801,3783298311641415349487571767922,30992789678531565930457468298039924,250273620774712451441103484,479948568225676996370371198,301058541254246842370396801,297423793991242607867564677,101210690182,696982703249649478249851455884525466817160,479958604479581744309408394,70457359891139638563532955323616924301,250275687007998150288773774,110873776783,86177714832,4120019202840080170389483819665,115168023186,23041411575373539355751948296426131,3733781910583005487027845075604,696982703006230821012279327862065770959509,24339961175909507221069350174233238,25475914766627096899847914417197719,696982703574227489305465605738508566008472,84567102106,308312981777792938081489563,461828407164757958756635296,301058836672297609680687777,3783299521304960605267365434019,295005647204108173386584740,114097164965,4209150892753042071183292895910,115168154279,3119720129029576518541408604841,4594210436187886253,2047375332365407694500056957029573159162542,696981374102783355927101626065835537732271,2545513032866859723422497837745,691534197451419366315262964140858274222772,195868859424670205243167413,168164137183839846872952371244856054462,227305210955793596409877187,3723877189608053071699988222660,27585315141253940271372237661835974,101209379527,276871759909884336914338505,276870283918123871910335178,250275096676392127540925134,3723878398533908688737902826193,116242879186,25475914766626949163759140548285139,2050253591235152467878991467226,30830530399284500837764638585557723,29856974740725743914825768682164957,28558900489821458297999871284515550,3763492480676610742045980365535,28558900509164714133691705498047201,102283252450,3773352469772257303688145933027,2436495720376259463445486867172,30550780918099388044007,30550618707134444901097,19797682029174297879332137772880621,2416744296976998106867177788142,23041728506161468258095874416710383,30506011840789780536692826153063152,85080734083956028483959120700346536690,3367345621852282965716307153651,28558900526089675608296515823440628,2050260844642496295448303670010,301050571432061101766021883,250274653576205597502345980,30551249347444802523901,3783299521305122734857977959166,102821303039,696982703330828645146361929322973008728835,696979375635865440794415236090395400508165,2050260844347294318453101957900,36749283285420354081553,2386998671724171143682985071387,6179692563211666841540040616293408634536943719537335243595,2416739461273719756106645017420,3783299521305122770042350048077,2080014525801965732134944946546010033034062,301049685988345562901713747,16795736836893035056838184507708245,3397354824757197266699375422670895388743655245941762302715029899187046,3397363055695095033670508101234399787041254445923075582803037058929580,3763492480381408725488492254125,2466271570988042082564615312302,31289353326164871648175,32027223089113253712816,20447135107312318263554548526879681,6179767398307549290022941419462939024590974881270152467418,2337511298759113074572677256160,9991860991757234742755532029807366416620098534,15603927256257840159115883222500216198038146193413973466264078927025966016648080430075,14273604057250937376766534466414550002828874751]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 19240351411811086058572338702519695989488678789654012703216766726804310247081951907719929289794536354174627573226047171025968078210932338279484430094634129896712323241846673824375974122010686826373007112665523431177030426977749621672969990153884064174149826816882096660798153370531175296723087731050664184633012846645390852948389625647137894878396329886152000862763211244850920794587860435048959436658595138126950294150516085903173312162503161290213648790238897323077824595339743282274442866566155942309030048620565987115557286029471942702077719031310342435866488446247797666445873505021232384610768873529073303506242474357779833678988672356903326283837532751720779563894401372008018998725263695696276930558039705245466758682406537287702470555747037908194052683623990552038898307252710085388319088272897430823655288432103950165764537156255502973451309064071247913287829186247091814101240320051385812273791601208964021972324631213434113538819899737061788995065476109581909927996590941394791214655809148196579492387137135441527679534779888452472958336427990794752427013299190987504708894361882860510863077152477145467315110349139261258106955577541841544050182027417105331312173213911865909960323742173558077720766607169691782088023058323420629722849511066857738438485663313145772027476766015879072674253841870440785340015856437003680554874354299494578979417981368900789755437094466183660733753879605911107624034288105936885496445806495709861913134749653096673289190559289280668916282031300860248615567636729433634672335444001220641400547990000321353014126845294142513915073233065898244429817433876394877452184133759879819748090435572241479271212003613939369560995711079448707473731507159725419950455055444802070885626747540931452500099373112362738070720488556313091231982676207567053134612623790748979929797923518899841173122639049540462255612650581374289244881034305910747038230243751961444775099974127801564268879230768336444311163117749891963185492170745697986632716626768950433490243536676955471663490249136519330094567420533975984913069142264821941937405586042401412681682481974373129762288796147727210486291822503054777996931216308195593518642665178547416630058303482337394607465591280877009027373169348933479599803350353681619205582323324910005513561584157416820569684810171158498709017508770590056133943077248709915533333305452058250884745329631490052209729876662398286483887251493011357978023856041270478305147009981408150632700155335007104740291165298140087375201788768312842428202920583297461400536673445711027669779805414163609353543295897094814623522551583699019801577222771760507306566245751752616902228998046415262889162801751647361308235167798863895423358021189374396855068567136058034720061533886350517167362984644491898748953989664405931705189215865438715143716153307097815966947321944361747159809617512548655187640491794148827684941187722657641605719128965285069300824962255685810174337976465525946323063082464271174042701983191947318320970651074266414645110849145257211641480365752764725862927082005897012819111489517405691241882908501478674128485611459438929059513437014078584263127927449180461997109534165651802703135891486511589621482901690854210705890963037557665955632981968780862259581211093590196655264757229690466712933549265560640742268285931798533486765450980517678610847297882205193773)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1747775317240073441326516306448485392192591,1127142820383938031438896024819165333328980,162182611222614765630675396515649852506,25962752089563983969367094224262294,3109780340941191465814249510068,25962752021863695313034906650449077,2050260844347294318453102384310,3763492480381300654490599134590,6302376021042880159759138625074575968123346777094384686464,138853896477838375611097265760681574115503314179459,2050260844347294318453102253445,14273604069880144997973094327340963007432758669,227993175263266558081669548981753403192572624062438842528165298226557001045392,137590514007600626735551793025944032672,30506011840789780536712618435155361,25962752096817538850999688806536610,25962752096817538850997489246410147,957919334897534340107523926386032189151700764518159795,28383378299917464344765309691092507391659840881480501629848883329527879148,232516635032923867912317425970723114210257334045028123058276395748729279649279]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 13817439294902822858951843307778967205192475692623155901190548850515550941444383823040022435913436983769940555378169315036235912392113964185234805192249791223753470910872556551450602953149055768094509249841714012169951088589648500853240247429298556940877733980464206517952212626559926721681506993701328489903765896307002281569864638964906207445286037718657440830897543674514764116353705948892681843601445766031671006478851123786800612034081293166820775843245848209120591062322210422895966838687125879001708314291629033531127443996643258938588690083324483807467439799727211391963607580930619969674924226295503499188326576241025375577990166217651319966181468063476603180155794094370306448971826562498912487053368193983530276397555061712290057195500185354814880888122019423006383710014492004426076709683023297248897533942169507753161923076787113789830798962654850931641580728455507830992712421260614266527319037687524168459723345361515383330338674538444838580491589845485638974420452870414826982313099987845482727035325969825990756319124591223696254682680065731608628346578397550921781210922851021193553092173194380769835892470543624662579378016867664700637472819492341213083290961527740434225814657666044021330248526366041043305830182634697705562627723606022871072332231523794031713472940588728807400568994471859293296529102590643920213287847205550031613557664669732176437863023510693647858676079750199281717312389255673417452710623265968616806595227944067764248450051368452188885621656978960077110943191717110144330332501927941483627466964524625135999303763087259535586555511408395027094324062276217983931662638238935358460961678187320733658224846027155034817058598038801552917746717632587213351381741447775151666818863159459061021784281308597607845399194607707389075322373068824765715808704980360941081704589536371788352841465908144661888792884022109169294044977656921834965150697920358573743705076442209940895550502056557975352424941452146774820512779358373712716711200344361708971425375808107936415331689914143065828528067055617874689421312510143826585168418783637409636638360780627488328609985966133753479457742218277572384221091757454920453338019835150604187917886476127894362492731696954211564041281148479576959278558129236007995983922609531658182192688186361323144191074292644169987423344649616064968384369085730859734022720525244199550060239546839364820464449955763592823018652936634700067832084146946731477280899999255754943547409231733412077023745193410494079546320969334794924970875597322092051582625932663374456627102531147022307403312742334000719871422955897382667503039870026437113628948280307663951196977924672996508318095559592135448870090618130648092241115389543319704667091545729741571430861245004522904484701776512734395228124277514461773962337290935713733640028420948450123567724604280564843156318825466896274721214001)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [111947454069,3179160593728676871368181159543,93912720993800165649560400503094505400338220488470,3179170269858320935179512321816,3763492480381408776077034002201,36749337333016075900700,3109852885197285618142229108509,769322779111442634168827209036505373166807851354986272,93911472059502274191895414835906315754710546945830,305885979580639835958941479,305885979562621034839185192,114094020398,305894981663805400258058031,113020540720,86176995121,110873253682,295005647186089369313842995,302259497341767517918795572,696982703249461283558143469057504709678901,28558900526089675536221329599469368,241814238730091270764697401,305885979562621036181722938,2080014525801965717620751525415156205393724,2268127411667032521142139197245,461828554846790343225612094,3793203032468739777816115025727,30551267293640841926475,30506011840789780320504639868671862,51628377755491844669467788241320251068893706802606679570945915,2416716485041508486718147041148,249922448552422044946299815446302037888,22068380839662903641572008584943493,33060294782833321351053,1822468994867658184605565196174,3464721781333927457030611787201581933045869461996289706624526920882140,4233134566413223436954253425699663055785869926592549952591009451775970,516730015204608065699336166800102208033312809392184165822121285618,34677582220585389636353620254442122879190226457790811413783141600872503295]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 922095894512010934595024754078491677342734609822331455359000769867384159469556685483794057031983550581456936129387327592576629718878071964545057399320443683151471023034248844811269131822491565446596539869347809523768590922821357193233432611733594010819014586771354556459263244190886389187894925308372985925815791871027089799735807390740368455874020940259364494333384119341939499560136337614446097260888586930771710641746471412484426861355034486822404425097969522152215882424378399196950127840781258778229081291686861027733724627310429932708500269616208611221158788620771267192929094693685943494136070966862746882624791853197937245092333587658701696224647672348265506420264242861165258453579896259516699676389592698422385141193443070665547945217109408532947144437722480588150074633358260493636619736333408390400301921673835698439022431408908917295142656081136323304441577729792688206697083776839866093186304524114681267153010905056837788303112589163561518249330501603363424080424976454493566129430430268961844081431140692478879675260638813911964956422198076720176174595277048931930614531680508526151273048294403743596680238977466100577273170715097372449660782470800877944245015835943769288694674909208429557362522520676824699986370768941289833949665307427696643122023469987176572755560186661639589983979077017875184022530929459951212101730540498849926577553312108869141983535150536549341695324676391921005537275046934749644354296662664355235555095938495198963180872643112369238870872346662000699757801679811603033289333310731389147684265745238439396344288090396185772514876104338043885946303575837749304242684848555198620397959426307784714566373691388070660993471962011740904662553328607547671989389307974269416778369107194606646613972631460341673536347423972732069709670924508816846331426000530807223506371898806709919094273827265036684822379356771952599854924585660883446949833264981467338404130415153509126558448317709022139374118793722861966183041745562159205610154694350702115951009254689717342989635662671115299316858583408447566613973965299361428163702592508116758042273484246636180874211668847964577191119491071531550038734748473592615083240404691744419367387670434531860768446962195530963347716098709358009634118273452358399188228184517547718519368367672944070955559460916929048242532564483495477811791724299637018106626347536473245710354410423515377535033515725342663038799393018517810392919485390137196227914613220478105408738669907391661231712581988005424963690397405030359761048837941311813132289736778190680717317614919531194211468024219991607965686410237386023638636265855189981219289443244859287852630889256710289694606527472536680503498866731814863720659930844999687701502185946345626953444241194691721442971632222325043753249071636757154191464396562162842906776733973667514534905589874684697766278018193629820118367141702360489498599265341413814686112714276677239886536803998292618035594493)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [22068053988433240810497418509588557,29856974723799011120428926998321231,37339633152170875230289,24583548243775866126092999677253741,2436488466673677744486849550489,17039478995369703277633752966431878823516477595,2773151323824055724554484062432,2466199027616526871086307973397,1355848464654430043798363842862773011486998,116241766693,29856974740725743914863152077510961,30506011840787714231125196656089395,295005647150034184015812917,5397335743342004957008384139956039195459459382,3179184781248341394178352879927,36749283289818937465183,23041728506159402222755220095015264,85080896313544063617944993504364599650,305895129976429694563031396,11463802741638461205065358256047871059614407013,305893801864919384413313383,3819512132756871528,34831632655246777522538,28383270486465297392460310039586472235672233035963103762787850975909943662,25475944477188039748974511996180847,696981373615926283982748220930853237168497,111949289842,2466271563903663596975080741235,277819036911230694093865231928942795127,1267801733813660860311990475141,297428516934256594264889735,696981374102783355927101626065837685217673,83086648750900355681845256572353124747,301057360662648111433390476,2436545287220325404174139562381,30830530401702795198825277953579406,99063208335,696973397761173752458366480077895551162769,28337009277541608233363,30992789678531565876407674893998485,116931594947132806552627497772998913278651115936155,2080014525801965717620751507369967074843037,84415795448678549124518348053125011870,454574999821002989960436128,29856974723800339718409370964760993,3654553748068777187027413113250,379620269776376397172644259,37192743583977506773415,212694653909695332687798184981312805290,17039707665120274029452260965649984994149538222,26043881735241000870702729293339061,85080896283817780883480220993607145910,12757158830260458133464823531191310385461139896,11330128950169420149906244120977724748571056570,138253991942917700901246200487795956157,164841148185308651430645697692759464385,696981374102783361978372380764608531012035,116241963460,29938104371886057809117016161917387,696978714916565614411619260658350283692493,85080896432399606458927044153314351570,26043881735240558347007742719269331,65691292666775102956408944336711229457434086825502108595460578,2436495720376259463439580764643,23909826915584906828261,297423793991242611088890342,28337117550869238258152,1882540576320637433453114757853023323190986990714303580098656899437058176289217017,216231163372373611740300668916846814113002745961950900281457562092989014219263]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 95656804935305176575796992330167190489254509027516778639035784147005458529127405282793450357022553261807676935770307923314729265367479494662853577427638877574989473626492696453868464870547199482882132784748908221822110334032407303621998996304103805242041383374420722103458404244833454927061723580183134128081199841376319936590045261823317667352071712350131260756224278495464937453293253699474690647961155275392328789752887165193295665987025988704687536578319715640595799239028090721322779038451067721030129341871186885664288966684399208082874528574501779382433383654183687116733949745191705851918507219928903220386240599915048072334046744045667524926673097805572177297451946058802243824182484608914273304626958398914965947878067711800295066212046775580022615211544799983062182414136704203012807439852228976806650153733892290693618448378732032014929132198768444088909551425346637569400937601444424207959192601674432241135303630060472564943708151270408930556380307010855605773499761712246697164430023711795175755136277404493781773125835900250241589895650908293815459005886977382063302402798213895086440440588215906528118809291828652077546996564045649217523386657865716351308866918873669453986463518150754494177476631699551247747217468703510104039162754084698997923350426555081888807093988903359715830851692593564743098728921081523338367609630077407901083185678848722254914550476493480216671725777073010880896160147181895825518198489290396106010306951862686210383176751856548921604213966982710926335985610624595377759885344316390319387739483089879763815721526407413036438598220884720780525605015648111565683647965995656222610247576670079381272788699765958172959980956218596840832512004014902379727208105210937405003256716006450263243612411577986994171254602289657360941687754356219444634328077332115574545342965832733299949458326978682089258433936603556747588008220569530919643143889153825791506286345205658610435052048766410418245773071610382533236381278247805931935849198257785940614046730321643460165574122076947439351493964298750581448768644964880298778424425981944959082823856144456451957028983993271145546849406572869142798544441776161790638749454290694979667471142928751604700435030969115133677111759073583833162101826759144059821314287081896330759263770158486266925802553026815640223870620284968444901226906170419132190150833145302300890029963999677017425426140569846395707851704025211290823490436946252911587941237838528673421184049571387895412187952048090440281178264697015098648681634608658920551768123178936688512527029277380345243871712978836679349998392202592688309745463806821616418667773824008897254363146242443992273725015418257574382710720285512288280139859372667590992446446501238114768433292775574806536361704094712440058346158456714406052147808659314672479388554832515049173354588496181468495402860148873158572837261646143768730698802018135695909728007572937135476272626107773258683954421720807231941300941474766784684932007023385789313140716146522275777678084445375247596505230745118466026153570698936498852083073477588511462973650929964302788)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [127827493529716385695788115310719174030158664458862099694392965315952255460171186537896464,92816416381585900419975659518699942309828687239709,302267467254038449236810271,23024274935508332681761,213351479115662274258030589505346083363,18287994121878926680831489118254099233279810088,29856974733472189105270564448541225,760344772278294392949019816262215087576960462868159026,418007174761042746336428041612768721801705020021599178136904014401,5709682305020641520207701185381106246522673732,3410841386536484278347773757660627895118567065675511998835199755393622,3289429468034939975290924186945604759780392334253073539128270347278968,33649779844097590303362,85080409535713575534610490663407590020,36601258895891119217286,8578361952818933813040299900295753530318514555464050392798433518657117611611287417503120467565195,20284846164662158320711406885870222,2436495720228649482057180453519,232516966707735215862915218504758744383258350088895991749662229574594898336412,163513542920994511764422228051204250269,26043703393285424503094476249701025,3464761280073075133968104666769093455569597759508936479521424172030661,23909718829193849739975,696982702357035260997469952365234935012040,760343313096195912180857288160215386458676877312629455,696982702356688631741398027796764844825296,696982702356688631741398027796765650131665,6228777326983657975591253155385493694877387247746794068699,11330020059812005459489366897154211496294587102,11329998233888314671128420675067985721249503969,11285538356791257764309948971861605870817876710,18287994119220470689261656782150674754013469418,696982702357035260997469970373032616172267,696981373615926245292694270235690526579442,418008781797286446887536763532052069312328482785778701575692163864,20284846158615905638880020959697691,383168100815253521239532163320635263188547134939372316,680641837828544597238070203575607013546787,19392043726113140500672379533663013,1125520325588808179065928100788835924895661134672829257,1709706229955822091901180772262679176780620,70273707465388666286936188028652501879683420300418410460556983243038122285408134271929981145569172352,127827129227423331994576904991745779529153345416390776459124083547582165758211112912198589,575683305415458081397096869480225337353284497376622204612422520932036415320629411096480350853644852272103,422945496557217894961840912854667883874938828438104381717682232308,45611067349035279276816062008117361893965422503275495650032074034783230975]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2939770147475287081680831116903489670737115196365961129524554282708599658633709639792744249081755668950485592732626145730773770273546632815477827680609062685537233584766514818294047462763674188932521143339172151938924448166114324000185098203303142073098888060609516855762779240913113189789139241786027976498666988485090287286185228520659532564928329523340473209818425571109499658673555266701668309243072926098108779004734020642900696025760404349611084401900999842896993875664869065546112642740521811343891525727634375831645389863555814585764879479354916199490937304525190458494403659072771582584095642414947469665497990040662068394926303755710520421125689118014118737336580974327899393892519262320122199932996860477465043249503481516126295280982571306144386484976945298998860116726941389262350030048623238840714917157173798295034298579170903236318988809709094691819421967908673821061234377488134462284892730883319796556797473880884434904908222241369347213957023775321736833611789109834768282098266091196357652093476989358582623352050409178905410515699842032306359816769525002591836244886862888374554167314099398391540261298970712092066172324077533610287578937736146912869168594614026105821298592324140444346229319777627213410442456811061054791865841921362673858338263120675437148173282501962569454266226900122717631048759880072821985747655737436612992307229568184558520909191071307084077459073705217478361809535480503525701213381158015856030696835926119844105725056152684412454340457066304924289759405684671846546294388752791353854422953486842656157802472663616456939493215837355100164076363140055376061431429221853838303504721444482199103092133988211135777261523020066020670439541704487892489277593731137051222585820999960582710539349994729613784046429913290626383819523019463084336846652581937929817518780665671167027754731133444731190793987021790738777375638140451709692894170738594361304248086746410158319212205409250745420736316649012247807665963742659768201146341856754145700264725832004874020346382526960807594495446257168677251315521755734545754031916433831855247751893881643022051019441973391131124430900847384571322802819079243300626758240984715418642110140524035149004828455519105986858576100027277175349475360328192893513791622446204670109525438810506298581454151991757837506057627712577655835193191997749347300413133974330338133587030962978394439299019432264770449023961452890327551375928650651531778279757455031943443310189072665035975460419164914058429119223817233804851936546708126434867478196882488709188006856483641662302631687435010901534278376603772425469920063064500522844639904950979185373944667255769238761483641787518555186923325151932444580108625879607383517293541445525067652995382033630077430342965116393695955642031186127394739566819735393127395214057907492647371023932793766318329305678209428326950449160343158509701096054238302801442962763709304845668298263588)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [33059484033738884521123,288967363785980987213880485,168166733777971049906583614693181070510,257528946796050265823354035,3654553752791684163433583877302,23041728536384761322409794609126583,15603942085788440070923151280062706939103163689303970152998768268686722099546517052604,23909772878986988362941,32321614270791040507071,3783299521305050712447506160832,696981373615698460698393135481845781011682,232139437269527187454074146,3763492480381300700669818608931,256314707179050564649098532,422944492171855466762898351676022502951974740908291619638409076014,93912810327470659238381996574008326058157504666929,3464771154707381670289332069754712669844669000253153556759700694867316,229802868571599980258404528042376486966428298002784808254878051760354582568355,575680297645285357432389561722306057678719637517576917427069268785555063325335859259949185876555177991626,210648890751836949234476992929600490330300535883962360711012883929,190087230197341115833515450404252065242,24339961183164980600127593654918619,2436525943521749829172438080988,696970071039894946381681397786508253994461,33059375769200366689759,51629113476088002468323064058737733240518665327591397468315113,6228732415037718272613237338394624224405184002000451247614,1546282956753453012190391264663277350198783]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 109617939968347804313252400647773131422834069755852552673382339964181934578958391240803239278786877001205936270794197979538705861894961041777456319764981572142343432266870343966304375759251921278861912581956781866347453674071432030165638684125698367272173324387758683361171751391717570145911518486887457486225714127572752553884932451882444595490739275551712561088416559562316621457861069237521775271512849877240900383332952989285062492343382928768940007106595021185797454842565124403854933065091551148232372327373619750129771547464688483470508406698292244263239870114473994508986039504320362558864079650214880824784179017623696975088469792377300634017433903529084394683929043780768744428494717033491958840942776161742859427281442370108412500983334603988502387678617417086136081463224766167539427185351979892886463318267955134187014062835123180599607010098781164878566077508641280213531903822676623945490062013377398404792745144024354150184695174668133126389647798443831399107588390431045923652087036846476855902574539781780875969437298545189590271834758401182729817730842062471410949611247023435630109300893144815164768337127317224907161522118778481239209840783066601508472227902037448048515060059527034071399876501278559224971068223553336741265599924468580092098999979854979266870235599293926160406395167958523550777432241071841729687897282895969686197575889341444674141211714029939756431111774290962311032255866489478707813032234802276745433266584759014277104442417572063391129627377777371320527117223871014609657589394344902193184217280543820821392231679393613062553901822898511613154196097778648473227821216353137799749838532271164420258669686821361865046502377200184374162910076668186568426339534790162185863007375181287299800975470897993351896005358463268816156763570457549163663530061365739207393086124809345553464776173225211660013427934799661348501364980402002697213084151624806859094652633941180943516995384891967607184948923381020577107088105079428507292492891872427471079556991692703635967088700951958884020727792097733414521490772953579787440911477320285106865996760328309854320981865011918050362504805030335763416722878469688768296543794673241543262854593455414940348848125218214735325305792821397871302681294725878752064259850109391096301714607004284618300204823207227004973719164279809756945520672136699689315634317040136903743223908298351531731906333343618675333321087071319286323181459672500464878758996195337453180442597758301935183284538244176219376317849723605261003158908033480258985030891344344415177618994508951228682513329860309554257826320061159990703373430522022902551718095987543950003703431275984952771595475358022233652233959467307491876212867883388488161654798892662341283245517331527930247512765437574953165837670945216623606962338769803991008390752373432197000690362715736199388852554490396561087769567936101717216754871457074588027858574931707099744301)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51628966329572200532580365194826965692379728700331776997236497,25962752079892577412450068075028242,2436488466673677744489534005033,51629088929215469803689033862589137717114418199461551685410758,37191446441718822903752,37191554706249825001418,34240472037204135485388,102822354894,3793203037191682791817545261007,3773395996563116707419159273424,3763492480676610709047746142161,221258367996216803391905746,32026394321216353148884,25962752021863695313034906650320853,37486702611429177892823,470287197922664710911762393,3763492480381246595901639008218,51629113449144123657910767596141572122061356099287506623045596,91354959443800558083804325121297925641318832218083,748379827763641401725715698690108292088970230970195945,87771946932054581336078753360565251778627679361588445008313435699206581131392409343512069246389723135]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 268105561040713135375369580606801748915087422917396452390902452017196762427754436596673851457111141388470185463060121455007534307276392936710310750276131620077204496856305999516446871004398729867369141811659622327379669847129817781299934081994494238750306102746644892322498271112523525250702134995522562039179791221306709265086033688295238472050040469882450293162912421039870616914111664009564687680926461075287086255133930681074982617513996682225654162064048421250931058776685903349444805021068412757881425181360642591100123008375982167195139326271414736771093487722687105303713307135938017724760290420412110969081046457854867771014455343457984208513277623456985746048463477063578167548802175152764333712528051441948400893946453027221862329403656354238137170538985274047705058750889438951662305738710044375812990324578488827856727291906235931822081290151030947112222638307410384213531158739416986250185651795170909655142077119262098515957399161988843627592928186672934288491714978890738414255345878611970368780393238854666716678874991108496653191378040968397120983119950417397970831782641669970046157224341643223419046613520431859213198891915775126019020846636760944010825760173906681929877925115449473542534429272944754014783770993054418199327999618157544107770430688420937015510300733226831361834094079607185364334100422961093364478982004667286035089172685068755283451610068550575485371848462979598107412131120665968302260900761329533068620678597153870851836726735883676961305741716006167225891032114181992852308562906009828365298497600362445578043228907730622815956496733543627660366978394511371004107494756227860173319721658315044045428848632636322601105703634579588403469162903950917015293369477958382933601232570114584399347164808146559688522375819403290787221771052273665607720048230977469059317007910042935881554905660163459127276477965281085582665482071297042691244517358553341457227842102725362003384386593055669605959113448499934919445742141485285746748407729895884517381645267318065285380502825122225074037340441199588005519572297762523083994786330576349070613368925790104687332384388731889152613040112820037570910841341626516562423640522046113899616006335317542633135488332681661607105073183785827674470906996711766138855024536031640910241390344169156235075586237035139855367622477099350626230747405451473342748021993912727737176300969840925260403526351840850297590439827534464038745016415799899810403004546290897582906854051574719088227239198979636015786807602524283276385567176699264321563979712695942797426336092360058946846240694565753113855167003398783494565389474118324562603704238258281977900168273330213852848834534154364268090409474178847583556109560132233988246307780067660563210309049825596065797253260546349891581736784096933892248121087931111763029378621831757609514611144000733)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [6302337110022618790436580339026730876398623493151601893419,4248764971648702732980422975532,459410703171527897864085550,276872350151616307126083634,25962752021863695313052498836496435,33060384698677232181301,51628990822562457322605158256644760123409946189144982012993592,28558900523671824005096054224494649,6302382007354300432541973820416475597687318532277277204539,51629113452142761515822965255330941427002844613493071956844604,51629113452142761515790276879728342898442105507624763939790909,51629113452142761337384315291483357766156359326437871891947582,51629113449147779107083962486354456622712516348407952128254015,51628770170146625147979690216620374953455385750844583001366592,6302367049981213082237858582370979543954216788692185817153,6302385008913332604372917469250203961639962320791273906242,6302310171625420832586843048452750385465275606793341804611,6302340103178730383810011678915321118048761580592949534788,6302292212328104383303896867297955282240818757619628286021,51628794672114519737969237701563298142040129645236299832401990,51628990831543750571743107569982773381615632843843939333480519,51628524925956544166598791591909785624257440670448449180049480,6302343099623131398289536709775999221662144241813717164107,51628990822562457322719499114592120166450424806507350498648141,3763492480381408751883483226191,188758245818256041771140290495912910930,32174472690159508332627,30108185147923100737620,32174472685761461821525,27451601799733551112278,34535655966782998519895,34535439789602838224984,34535655966783267250265,34535655962384952008794,31583672463447323910235,36750039967126250627164,31436639013189729230941,285340291935891636538875999,442485446296811935570010208,336094070185619924984602721,336094070185633119124136034,319167042423477278177632355,319167042423459685991587940,355439244482730615270088805,423142632894712303955419238,423138205676134613663031399,422944693235285405837634039995171552456836211933143474399067152489,285340291935918021595537514,253902021312832249476522091,406213243949297436000264300,297422908529495076428685421,308303240906033340366495854,279289906697023172663091311,297423793973223807016083569,1257898213499540007081870237810,3723878398533908730530352504947,3109856503562975099229216088180,493256788495342665231179893,493257378863210619048632438,4278468280955347790035913351287,4090253029095270880087980482681,4090301392622498481251604570235,4209143638755366494641562394749,115168223358,4248735956100614165207198212224,4129915473879630650048376545410,4129915476241102157048018444420,113023033477,4169524719433412293938318614663,104430280840,105504219273,105506578570,475112864947218479671550092,475123491568991181428039822,107651309711,484794898125908214825689233,489619974782594029768024211,109798793364,109798989973,6302322144247012275083208700964093947756981695101151912086,6302322144247012275083208700964093946576390074383740608663,6302322144247012275083208700964093944510354738128270827672,6302322144247012275083208700964102410385292950095051268249,6302322144247012275083208700964093945690946358845682131098,6302322144247012275083208700964093945986094264025034956955,6302322144247012275083208700983916704568776722268485492892,6302322144247012275083208700964093944805502643307623653533,6302322144247012275083208700964093941558263196785420181662,51628623005671524557481645678703634559071238953910800374735007,51629113434178348051395414224503509485128434812864355557089441,51628623005671524557481645678297857606727010030507715474235554,6302322144247012275083208701073048387397324102061222437027,51628966314606424926065011823188903055445921970193087872802980,51629064394321040342951946757398640675234263865307266328993957,6302322144247012275083208700964093941557992980807777951910,6302322144247012275083208700964093941557902893420188147879,30255578934535570727080,34682797512225863114921,4863988760683454636,4863953572553269423,4863988756925358258,769322778442371267581725967758498890359586000419070133,769322778442371264257763532452100796199954722179162296,769322778442371267581725947936951151958126051936608443,32470161148247404028093,1198451700629332496592531136705,4169536812676645655879899422914,2416677798529620899475105161412,19797969280834683930549271726268614,28383391788121735450056244793197275095542135342042287196471636768612327636,897986070980790432665326748704344868022670013302513881,51628377710591225233649659514029508180662616347401468723503325,6302361057459124616203168217712244199014765444454776479966,696982702600077546985218072884132665565407,20852704107499319129676703869444320,305893801810869576514281697,6302310171625420832586843048452763686895918324687144657132,3733767407458171298334319976695,249922448552422044946299815446302204263,46773449654087715358494396872403505630367335227754,285340734711818994744172937,1904778990938429125706558603946701198641557902762614106703622091706375907287933325,51628377770457621078820851148769613767238109827348556150120847,308303093296032159240266131,232516193509913507514523464564883847328822451668334878310224930843809604346349,232516856279796959829702100946890284706462629426677977226841457183456037872117,8578357878746677587229616235480886851739592896067706207227064523288650238849079099905288120476159]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 16927533731986694965335552217033085969061677605720064755037460988505346973265143927376563862949543171985488474806117252581903483464089072847867745043342319428462615281847419944144446678991641790035248448673109981693657183325733176904528341338223372024444194660944868652213086099516702048025211135624331097452057318664578235628765664399670435521040210676148386765123028031856335693514970258492050786035007575458051390141643772008206610044921533833351761759955651094588241046173956570007082176693060796863673160372960734238296479910392620602576513670266339708284361159360772438724348025206525152041427309957668679453872372437893383554600774477025614041052606838910520130454299203377250899742949548675124859349454128118170714496881659584017658224509240329017130642310670910853610434854810381710305468045846365686186170660354785966773676586991028424185545596174733476370978329348567751902389026120844954521387910673051742583832584528967434318799821925674186744511702705144156852868272599133139341584005748145639019501936299271448633806460235929229765569715831726802897210535187442755008638474807241561121427405420392130702269370950662190440429734161906573922127565908305930241093826780007049750459928702621989952504462959742264385759803740740735239036796177467451967055571875799640218171642244880082457226883694163062677288675253923346024047489820596828536635177038432415909440668732907787093671484837038398221432606847600099043398339425277760220179671258625723487831124193968863081068786744107607658159557691328699383855196460444789990109397762123460591801724855861147633471352554680214323602728205453191794407107360296769052929929439090027666625101167312368353207015923480229942787228221473194713737221180079150255467713857746022109139209464961128535408457771782731744324749135249683247191461247530383345605009422438851878528262471481178944787318654146921627687521510706824639041317778802096174751265596928572596253766988278140880679354736300853186203673333937743364672721024470365694678436773268603521377963507355902193349922866487589922123348177091082700148321448828359743804872235278318986449847891127704669335627894748836299640113140696579071408792827516569514995376172553685189788034474512279291390041715221659132043601793964106636972677503130934039590905537400356946227342674165130307750669906447566324837097915977648035424448439831122425331569927329354475452481629808263196015421039718690624066909418145561791975443671908247159678123155861649776461708063311223401871401985679758200264065847184610225024799818082050546065741616844279781329697495880699365674276665467105092450530409941703642554864014249293893689787982001723429952458843241502465488142252850071900394428101140335769059492758920057317307475085757215171572787657669883659022326992124918742774985351389027801832374491914254082123779400393433613311253568781348242752952331464368974131798797903699089687154257463149800685780903500555877551826946293441427687139563416919536957235247121813237577813392118143933796891554952521084482210424018671375427063931775338621554944785446820062809677950240421799771125941972253171905002109702122992385421614893525849622333048467207119683563780621046093837533302857072378223023292747463261583900386213128441802216587353698520961957696680966109829656805411795608899326143661976871497348603927058082679436978297996250072423355902733983550441)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [30506962616218127946426125511303692,15603912438488147616186059174185783585209097180618615400987252403496556336436152279601,2416735833167861145145346499170,232516414446687964351087908269433932201289854631702805191374614613103117509231,2525695107773648276458404782762,15603949491958580872814839742059337780966767983099053620839314727541099830460894585516,3179299630233844138714673980078,28383418777691503056582005236113854095430239042362566180997890115412337327,1904778990938429137225693156034527381554225790291577299492376599852018135792526000,1904778990717600204201030241950602756465669919811896193950111217976515526034629306,1047163324440149130006569345766716756186254817912551675023676868971044825566115883784248664764,2416739461273719756116578149104,28383324403065613710268977608018047769631646932143188139081015705311028032,162184964378319168934655794120283398980,1312287004127529658985087727291440072631110,34240472021809630520136,308312981777792936201659227,3763492480381300689674971227074,28383135660396857387240560566514192996412483977462206981571552259718259651,25680461966938727687109,270825064199759061132026823,183777976401605026627986380,2525699944067294602927847089103,127827554267771089845613354645235041367321628940819562338452383592061851556498669248619483,37192960029468036309981,28383351379469134362116051589685990357368481226710046565229407952436634605,310731423892980938812859374,167502525477800362327216208234809533425,460619628919076135833969653,23131806261673121211253727486862711859589649029645112692378976129653231253420389082111]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 41861390972909374592381067393105610492927308057060903882059923782722609726127646009467771391541997318147874981782392345789636692494364747849224679763466642734116080264181821804614578249608398527092229330064917866217478794616894182586107232238066843435466879448555735935031011570460911671848942793983299586445320977108279242363526062200881300626885193565466673414419213397289898258459497506320362105057949911311455409611855237021329270021352001673688355039564290375174100131908780898146984428366824918596353679034905170895020822552478007927627227027387492788763326381107053058325399991672738395340420572580545528989078305446249086277496801983618917325279978339143519680279681594164458486728622366365731819737421062863682080807842230628409696918897449039644503090685138461595041642982418964539847607480716854888804076340148066030984035465553029099404573371356946862864246430339673299500544023945064286388195935544532148994880197068579908731047724217834120043036032026744228169471198752935632367980898068486426767540710570758946627911203371157924248257978371679194902824932250880748836992440703523635208678528373066162313045387947464260622066871654315342185146826102033158281468750117046204101590875802775083532234616824167563654802996732329035834003398797820274655287386494356863958744699870609200910358749471551126276079483830090925947187527747970305740205674796447148645133177677021431222082237659167819434805713625885253200545779127527665080336400634860889677920126979307217558961433413749463718911042019465053073022672161275387258784828164126069945422320666449923760624665558828657528318541291492635016550857754538982190446344527721955731689179233684267536702122602965317973710282259107471667536522403997645330701495789973680757517770757882297436945372657568443753003878137091472910811022854641816822859617608624258461590903324768122188645451433509507786085666684417559005128935602413555642015948568608119184460712119432567447564570145602169689905543386078971104926156435516463220704904208198104516207166319571146097808067091693313173073686447119378317781718234358809706988882058937436282968444351161740130160750772237077744223825759808723354413612265324486675583119665186641213627302793971501439832937885790107652992580075007884608157059064989676634338707185818211757536848522358243126268086960914434246539815090611628510701643442491061218621128476834702241212385092007391582999923662850157766478000813712687750155754453500341298313843459538357752416754829336338278003202920013077539573266472605946248183536949949651462860327838714896667604565711140680279476311315136612000731738043698317879771141826109157220941420089500506674531639516241016812571796808189527642431155045206429169560218411502264630577597973520498387513253174445116031342533665801571707076924448774233714362856715918283309213858103415653540429402527403155044075330655243728797209282347003985230883823100922262554942444244709332620133527195226739428956308576)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [302267467019820483630146582,302267467019816075650638872,696973397598874853089400212353379520750617,3723878398533872701730917557276,85080896313483610685307660605618070558,2416739461273719753907621897249,5709671412662073875523515135925491547635229730,27156778182317086843940,1881891329073773311748234585128,5709682305021128525822782831440113041165558828,154209028139565681923057529752102642734,308312391481982578569749555,2436525944407211570107343938616,2416739461273719729718365955130,295012731564508993519985745,17039478995369703277653095779545717292116386902,28383351377824835179982517836398021184212229361999779093772694566714385542,2436488466673677744489534301319,422944492147350515578224921345979687119001849474458110397775258880,34978377824552296490241,85080896313483610685307660605617284356,85080896313483610685307660606423377185,411048357058066173695501607,28337333651061303846201,232516304018739833683788951700577807478185756060863291057255418019554092557739,166173297343346817027320409715485779383,232516304018749706711132816077279806450122076204164794547419720487844653213183]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 10787979001671165354918079487424798530518225731137186941300842943913571560325437346504459582578637526696351600318000258903166540447496393974774288642359077945060634821599194429343472849355684145071094329490457447502717275799219945436549122892838632867156130040600878556638333482250795770403742933389469955009088991552813649866708161117945630193230888743432680209991766950672774706354024581622473945272351513752622942413780102863463375243784406826274634423074340797341266808344029125902250939266456943156085821660099793757781504425226994083595166739193563993099580048379935288023424441117410395534082319131385682282310703316732249479969548843675461920130797104081469967602435105549074590771287013075056610891331547250110791350076411973720082059356650105010736133013465268982712853420107422046331410543014343540099485711873219250494011871760941951888847335114679307913126447336805638598749784784428262737886365555620712825148164833563013232040272424539202695358567500126106425207036393890774235205342156021094067919234415913286255700972902357133498419918456524952945142042668197334059869191266957540096795931578971544674971090304429650927487578369180345435193788613684704449851021242283105049587809472205039456284416083977344684671557729225514597586647148428596492147767294259126634118407600688288640641520147936268434736234985294810660552011684579112559170221318126199453178403500671953618241688532879436569221537501956095538137831967346230206463548657227612178059776174340119141524880793798948963730209932025081952756557084068270331530457322338693240851706250576559858348457643471993856114346439196305221420233424844857185698201937773265501632295839148039574206868325327903046295062599644816616421045237812831238801936031992435298732514194572277410666047687910054675114907575055090891972777891997273307742106268935019673839977016462773834155388306709486624767167123471794259445599391748380901958359440334904803341873351588982738765536676192507626429630763084504597008220271373085670051185541451622848310341399048378537314714159843203111386421871521822334399233482870118922180501971669486420509854452367947467730643008223157402092978635608297815317563424092117893584047839225259447944545939002444661368196758377138632078520296707399098894980125640190660062273533867282438672102805968197580070159647770572402301465248749614157234144536993403493733739103270276048208008058132907814921125423751773306258682429825174442264703636776178458688561727675073703832183281348309486671583277276867432352442574738108235265320380221598971479907077151765010647883915765405581402307611565885641822672657399576875804376285533735218198160331120595314654449601419429102436466545916603736979592521622168548553483844529871076653818709717976154325108488321040361293776904259759664625622801147651064564702486473223059268969357212508202979420707815878189506812369977010212236985901943167484320525125564856303465083113364857011396284218983903190057741438440600729522019765)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51628721100354108457826136094491146366569484996091159122454069,696981374102783355927101626065837685745206,20852813049848373813026769561691703,297428516934256593191151161,299834856075427733699995196,3763492480676610673863373530685,3723878398533656513547049150015,10304702164988673919436088834696769,3763492480381300674281539544644,279289906678997778231404103,769322778442371271570221360436114409687950775993935437,27585225980556892053241344731948625,305890702469599640033044051,3109852882245806566348700853844,3793181271361012626553894807125,3109858921414632362678089492057,2268127411667122595333709866586,365107256982870868519888476,1125473186273193690495435806302118689965776031868659296,6302319152918803731445221942400015165364867179359000503907,4107742508908422756,422942483131405431515185628831862648377192280600533312682031752808,2238416850724183394544560219753,37045314008291889784427,2436495720228595432264582243948,28337495925805704816238,2297896001934901052658784937584,29856974723800044570495395249563249,2337507670653596706381431481971,28383270470007238344476744422159047824086540982755525479662392141814343284,422944291231055125896732035131257197611185636489842724187969857163,36455018197933184132751,28383162633512784452453941294485761959519159301480690884549478688765683345,769331183504126181747455901207404494955561071997789843,34831632655242214123157,2436495720228595419067758454424,28383081740505330891263760867465198449273928996248833287746842949305411225,191033302206723878061647514,2357267556533577324573147834016,23041728512206245164304390127396516,25962752060549764262578405214037670,696981374102832883207163850541287111141033,3109856503562993133419739555498,168822178809387606603971444087015483052,28383162633512784452453941295422442267823283786505172951549120438691341997,3763492480381156550297638577838,2812787161613437932002821416623,2416720116099134423836301371056,259947093583189105867269810,2476177510334664067738701997747,461828554846816746537985717,696981373615817302942164531988236096939704,3109856503120091105275994416825,2693894148418124077380078544572,380830377250577804051326654,3464734948785668812153208973214966971800431440681540173613313937548993,2287990063768852693607158785731,34481304692310739782954165007099589,29856964820279730287453196325004999,301058541308287839143503561,229723062631075845329594059,36602375944750834132685,6302292200999905456696606676806272690318754348044654126798,23024275005885666862800,2436487257009826217531498342098,4143813095423583955,20284687688992545070144558971299540,461828407020607583086946005,273244834714925284021348054,301057360770741099560052439,422944692891991427213602076398315533687366355564709100057171240669,388084079850297963568539358,85080734004727866412416634278225389280,696981372966780223431342817348940668380898,3423140386208720613,51629088914249694331027152342971429068132613148309551519803111,3763488853161210035830299436777,257529537037775644066326251,3464762926983458044621898055640445357077335447206576539986354630993649,10304672454430092956116870290122482,10323273131373531958878941419881065943535282471914682132217,73112570400034631188710815706995173115,222466703393909317098972925,51628990831541923382366225786088199735618789061911031557039870,23204334450932379557535878146893568,23203690676168195185877944975697666,6302334118695569880105729503722057720377781917636963510019,34241282748907394606853,696982703330798934589699265315005591987974,276870726549892051369928456,3763492480676610709049088321289,3763492480381408725489834436362,3723877189608053051911195862796,30506011840789780536712614946055949,30506011840789780536712617361975054,295009779797257610433046288,85080895838114635599865756829499795218,33059375960523979925269,84415795567505076860223833260879030039,577178715886279451109385750502753301636889,270830820106540948193814299,19797493857452180447155474391050015,3763491271455481086042254518063,3109856504005751019983640274753,36749337333015270106963,696981374102783336583550101968689448757076,28558900518836120726619945607931734,25962752060549764298615998326024024,4080405121582948001592711849831,769322778442371265587883954272874346026555665026557908,3763492480381156539303864477653,308303093296051953671120854,6302292200999905396802257313858973296660387021689654749143,308303093242002159461771224,297423351251352848142477273,422945496385533495959997553786465200517649128836203954094824368090,3464762926782958611970787719808578520519925863289259388888899575523292,270830670784978366701152221,3464721781534794688614453831604034823048365958364040798651502049011679,36306507388855183976417,301058097577522590191429602,25962742157029450015565003040401379,116986019511631773278714811225905178597,23041778062448813709110373809432550,1546370692859918862853756888927043240732649,24339961183164980600127596876310506,2476149696628070683185024575468,1904773562742534371835039269075164903165042422307589739804148784035013927609214959,422945697718706586699875418258736051881799847292030780407509592049,25962742176372263129407868882036723,51629088923230987401666577281600037212673730979334881472325621,2476144861367676229619079423990,37487819466748268161016,212694653909724356204681992428796258297,37487819605291029800956,25680714304861597837310,51628990831541923248605316720532265729044576125037423218829311]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 7430134796676250983581742487498631534009116265297826044856892956101389480212733523033905793790063321571749426709617611027917107857488145149245630338499645619885792108366814224650284884253861530986088500691563109165804351071586430689325896838370467843330060893265303732136808672375352825270264577392938731991944991813022329218547749288696167004219512028628552494723870610154625484409722946143722548642436328219097354623993664116627575607118480729151755664666385920953264649833288811983653819833060541205234062706795450098226540815911823602399709135633839384550048907298298596475663337929478260031649387950459611459656670288371840428826970693417627731808137851318676856048667697354051191144285856007474691879486722580325056826803604253742817437434473488674186712324814783466439982586531657413067142529181601929752459367454009561775117295683964619903493155830866326873153275931989345350367804399198464710187173812284783836478091900855823896983208354357101394446704409612737880801156145252942591065624470965088778841120826425697253399429234296128244545123455763658449665888570655947349695656628325003005060477932866706832694297643691144891028774584069050340869460854586676782116393556325615527073051652158041222246042631104384309913429537404123344470752783459302578872327474982554846578386793285825643791228706332326502277769976170139822662277869877490703828638086888201235895494310917424846286300543895452995211887778841641165515207914411653127384297353410426275314981563214956309101272716421841589125475352887018127620184834760578262395264870405049748627401850710480643721159639164988730569693408837818001433651227025252377163171059631604008754293286543348833221814739448219238610072031421444091504586543995076062789683805692556880551046684863316266654252803087083055624200537337620519227198368635550984643063238433976215605596845691170949922004433303071076885974770318213955777184063022284902381592625018041741739728188506697636705962973764684382502606391682407830112800602763044726044420106866211553673495134539322880274466747143138794124803927609027904372693034119324394032845503237904672124622094805031616611683954238591016970273789939895231604972977220656994662892288311932040151698979639066461686735411349300784561709352426312630102275952024483576583685216597599658338949694329979085317552507138898912675701572124023804844213187782882651949325739546462376798800107213641334181455282941034657161604614494675276954705275026164928949807173819857311400519557342399428552414633957287181344217427817881318457824986324091912554803561669754934145995384224312793713760119117215745450106901457065366163881191129281984455870489591762447511964696813697228604648651515544744873640948257432481769383985320182427174263495739935238773505627271897659839647872109298926948111160396727326304568309283300468473897354122482667120504370475154180981766442839978584805646672851492494555081082970402660145229386673722403393664151409331866024966956614294792863302604081289876763272476647635727274213125982390141541669297549978831289438310003198468581464490848646881412002114170353553498223267835820721614957138533381738248253235211785855447046802066311916922388568449133951018417943147235152344864659991804986060344492880413894982461606673656713207676436205053408924108642935401452697447909000991317927017213511896479873003516740837567671314441421710993709935492191510683551303051047311030670650840738447291874087405278859339328839797580825079469449656964097)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6302367044865957427802948558948298445243138284612501284864,422944692965566190644300920615798351193380283287392377688823343109,301057360662648111432378374,85080490189924980418096507144166090761,295005647204103770776643595,30994037586171907878884575243020301,36749301299813494138897,257528356446190115056560146,3723878398533872664338930378772,3367337155682124784364033812502,297422908529501671079782423,3464754697251131633725906469237955785322648820850424082483882149455903,19959713518990767974763075358468162,3179184781248305345582339827790,307088411101201899805124687,3464754695844987279223363152024220942361807397439989991085773398911056,281709381649664939238500436,769333740552128573540138751126038241153663017567037532,3169263123504034417097611061343,33060384775652712032356,30831481242416236046875731857123429,1260165177169609706096111527340017896493736958324058216,223678285904993688700594281,3763492480380742148762907879530,319171912363912737499261035,148888384034578425415881143516000200828,2268149173217337386396398692478,243021246520722781740607619,4090301392622498481252409878666,34481304688683962324103680413313164,1822468997524277513199124162703,1822468997524277513190264514705,34156845574283226997105035301398677,7061710190710073495,253908023169185270478725872963636603033,10142324010852117916111627854063774,23123185018779166221138430469646502,3723878398533818590357076355243,33797822254624552364207,276871759909884328860100784,273244834714931881091115185,10142403264407387631154403240323253,37634654943364911507638,20121962889880486367384436092020924,37487243005998113794250,5709682301696517132684382637595283649372760272,37192960029470452230354,37192671700111676975318,36602375751210209683672,304682366351142062699194586,37193104116061560678622,37488324131611509565670,93911471977828524280370597825284337913927923312872,3927605124642089193,29518339688731844585708,51628377710591225545860092293458301507356611529597977638643951,36750039923142027225331,51628377710591225010604091915132798403322935238416805253261556,459410703171512495842437365,276876482798848542256015606,295004614078322860752021751,51628941800665908922940922256503328357263999029058283293288696,276871021877967608932837625,459410555597559907776637178,259946208121428378947201278,513811036672437910421022975,279289021235282238562314496,499298908349725261288810753,264782796915679820830976258,454574999820965605759789315,4209143639198070324804252412164,2971186667866548685143282329861,3723869935610413561351290267910,3367348035571725408464978880776,51628377734539757152063247695493620155029144775679019025082635,3783298311641415384663353436428,3723878398533908750318340188430,2812711000024906160493820422415,3763488853161210071018967542032,1267792054142494204109090367763,51628770125233946985478203858867929556335544616246197836228884,4090256657200985369275139729686,4090256657200985375872209496345,10304553583165017636569135665096986,23041778053986333224013949181929755,20608176124192823071773857920723228,422941277927938087421046017238155147924857353598442400856447297821,51628990831541922267279955893799938464771057514902428604344606,85080896363065285472934564519535356191,84415876746671973370733302711711672608,85080734083947566003203784101304641825,85080734083962073113039159651401115938,83085512698250258351621328679371319587,166173297363152648434486575964558797093,70456386216586847059251190246918007078,232516304045706362971893275492186193082785249502212827004003592141532214765863,14274186705065594804948363146619334659224283435,109617440305272269612466644128948348147298585487660,128617809089700860333219428829049656055407378114865,4961077789709088819756410569849516814822457746616255908024007530785074,15416443847322498311695915800865076,20609146767118862710722271262976316,37045548195469024045377,211586961295173613380839749,232515751771187366251805386362611931417293017285992994422131593626285862463821,691534197289090745501036469582223857690958,51629088884306447402603848264364724757728771899643988148660559,85075865770822369042751486915555174736,1881890118967272017599482243409,3179184782133857213492353771858,691534862065506381993547226121776928303444,217629670238307298462574934,2080014525801965732132583763304575209908567,307103759981406268281629016,461847149182795861154802010,3464762922363143272655925607691070446921275403468730374413872904186203,51628500415009914044648506990596698405688132382986225378044252,51629113452142761649627436446514680276217154249383240992729437,212796772756690750714390878,430393531643407235837733216,2476177510334213606610425719138,2436487257009934310518014191972,296213834703536110908844390,28383270470007238369005657657328761283509750569652670658376995543937624425,422939670818188475512971427709564657986163204974657441869552068972,2525695107773648283055474551149,2525695110135119790055116450158,680641838234351290371258073467804696750447,3783299521305050719057461848433,960849276335010646989219394831348487276977704111647095,299840169314225702336866681,24421288964529243791253746905590145,3464748112821882182514641983093206982651580151023916193920680954603908,3763488852275622205095306242437,23041778062448813961316353404709254,3763488851832612035582506215816,3763488851832612105955277449610,232140322929408911361878411,2436525943521749829174854396300,276871169560024181851695501,24502408684908899866776931010029967,150218342226820857967099706199779584400,3464762924773967288592891012266619514478696607443321921841711847745937,295005647258153567937767826,37272306354354142867972021413906551431710042630548,37634727007558166063509,299841940706251251742550422,37488252021223999973787,22433835080338885355933,422939670205163317114058010740259770446829477017360492291536890272,3179184780067605682460779096481,46773717399171625735843722117222749611707318446500,22433835009961551178150,37487243104964090767789,270825949751560991858010543,23319422911065019689393,275666374730075200696232370,24502408684908899884795727566809523,307100806844889060970703284,17663899846303076964073697593491385225784404406,2832519253416520878227651766712,2971186667866800910915966478779,85080734143406172115689785660422924735,85080896432393562271902303833058978242,51628990831541922267279955893313160639119120703186211272305091,297422760703314519340657093,6228807257077517596152743922701998983045415326548231629296,696982702356718342302340876923363228920309,5591010712087587529969089837764745215992172506713628781051,168167139356794958672580839060569991679]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3698127605860768252834337419307242301155249953715880095363764399816249019811176333971348046820551784142346876078151596748120034049909086317924823318938943530603439527745895130476084013256082969217306094235173058076662805206359806135200027602267240742188529369886742583108874836984014356731428788645589009721255868500775531150379375840826530317740055710995708186438525624403322617152091801355238677750817750906968974154181642661621484731900551607825811159597842823229020935248690614276268102174480392744391835597599708922349949036817229151650393815392563668136754538325170466086699312447378222505387794994019671031811268406169625174990768917393123985199286948079649915651606246986132758607576129840372610804351867272820759784759954456932167035343588747101110069729294571227737945543181336220334390353771639659250502651567920200029621529546871800350507497919476568987457538827222696514072470112221271820979177370356106382014506656822557551331918391828621979846756870522987665869061395402572698086758611605719298982387238574710159124883987936247700550642435859565270475428933330382351866619098571393415406999169667597266560841483185448262800217475990862435180085593607839192281033990728525997959837728731570417398530672162248645476304384811656582774262985805600686139517045923676596904723483386536769893371885416145343836212158302854766754773510406692735207198230524154496550324047961912409433724529948282530414314376660961902803142562976906743724332006786618333397725857660437970869510224782565995074480381774872897704134254770296699644463862141638561049925056142170213793431724314850174314003967859596393629434065518752521356788688547712519950251780005000737756262022875471584812413519167468523159363425943745782877177359936593320208423192195538200078872389551444924304258226501236601482074418155931556160471291803388116665855410635054268114030214295979044487736739871070647716719986401979135017453662558657857079026463390187735898018870945790925907405145712398198318083503989324176244568884257277943380016736878221862350261764150228286164347435532912237405650779416592588945467513179507507345464438764801820254640630118514581782430836607231986934167481210676369091145999150757386551361533207740653565145877644582820902259753564344423623129940352091881166780892775045505582163702058064547721416206940788008763312446739619074847330213994720287441899161432308772538641950147051669302893488638027141423201334255354608654687662926965665694223370439355790813468447342064457207488154245575465018375083751326958952458852757179994564236668300138487496246311545869154318521206477315087356556005840658763802187525635095749309833449869032759028901088871377011085379911188032380624879293758155144029811955363595007281345073031193540395894478776894509872944227661051117470674380395658414832582611326663729949811273803055503177765378021072484253555255324360297483356751718769233809975468081080196228201558062123505690298175940059814737189300081644153398958586762545366371404845015703848331960584010382288422878218031281754845991564848293612581116815409317296358209655478731855059971016582152354736463440353635752584624082252384564103266365170900492431999276097877946309139771891279160317189996758404219245010167725656281342235229521108684019896086898003586236129864162529585818292996724234292066997912584975760347069855815018409137860795409775133713672613162546274548169379735673629630810684814501618518895837672269012145955012562408009131379034687730223030298941971691245242351749054385933097535714235171849455717000890533234109119537812233095889627969013041402027729099964622623723805214884)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3464762926782664366838438019568005308627346867738526053710356842719771,46773628196183519885818675544359590358475860650526,2297839181240535336186712074802,769331914433481477216057628552073435840320027177167412,279289021235262444668561974,10304662544861459577661835069663799,213351478877943934578174558548930472510,3179104981370069146353374014016,3496097423040212474247213230657,3119763651097492908270991452738,380830377106427428381633092,3763488853161210035821708487237,459410260377623521054337636,276871169560024183193872997,162184639830051325739460424228714719909,7133802972878187174,8276074915343749957855447611550375,28558900518836120726630940724341417,51629088914249694331027152342971429068132613058222163930000042,253902021709162212166838955,301050571432061099081247405,301049538324314381729180334,29856974723799454220641849069546161,3723878398533872686337485449907,3644650234838854561046080105141,310731276337042729928239798,3119687488328099291270843738807,29856974723799454220597860818660025,3525789855851890215112350804668,232513542619161862335345617602973953627686870844313222020063053602452224027327,673062992322083862466392967062180913296743006691620033850476014274,3783299521305122741461758978756,1904774467147267803964112144558176222644271564410472282263803784191203179448675013,295010370147117773816507079,19797969280835569518417393872939720,187009140609789564987637174737662726572568740880430336001279648318473020563421300187605706,191031531319292801675963083,191033303629931729860307661,270822703088643395168545486,3109849250008075445639591144143,2080014525801965701904715870424972638726866,30505942506474107692912768907487955,3783299521305104727055732288213,28383000808003157023357619336122103704379732119472504405696534760340466391,78947133716423897191395686052400048312632732759208777866160856,78143664694294402053624705006229467011371631262317381448510169,80554071760682887466937648144741210915154935752991570701462234,81357540782812382604708629190911792216416037249882967119112923,79549735483021018544723921837028449799977382027346964911663837,80554071760682887466937648144741676426553758898461210433727198,78143664694294402053624705006229932522770454407787021180775135,78947133716423897191395686052400513824031555904678417598425824,82161009804941877742479610237082373517677138746774363536763617,79750602738553392329166667098570629613893834256100174283811554,25560142364285884263260421863314168013685055508975223981119598536342912680422413642468,28383000808003157023357619336300531444039784563220110234579380441574419173,1499393766106204931247779504090232719696845594979161578114623879230513722121446407598833281766,28383000808003157023357619336300596786230412842694640682739515138924292840,358266453916315033704838685911914686335167621190422000434600674852796355226345,1904750941136173976251151299391590006749597579648805329554312372305880466906557162,19489302076080480916637103404466142522307352507076036236118748013813416972651090619115,84415795379334564111387180996718668524,232513542619161862335345659509707463703190666401479016214451250552279094471406,56377825827973983316719,30993740473301988494159119545903856,1556470559302483324594668413945547054216869543236559902098103607000081688000262790390715984633,3464738239794243989191028743111792490628667392100847147040958547766010,3486291835015143842081210903291,25962752060549764244564007510256381,411048357058066157857319679,3367337155829698736953710193409,227304768017763045266860802,308303093241988962637884163,14848506667860637198618251117603591,2525695102903041231291102735112,18093989320935847619412965905246985,28558900526089675608296524681816843,25962752079892577376419072032877324,19392311138087768353205249578052367,275658405358227417025391376,5709682301696517112872505862614483629014395667,297423351251339651318590228,2416686261453242200233012407063,19878583880573357099700322149083933,11329758689723510284142246238515517569497049891,54441328541474295489380764144197784135567960249490826860079908,3723878398533908750322634599205,33059375942931793881901,28383000808003157023357624451868586877830891894711793971490631170394368815,51628990864466631153108657765838480034559598487617769934596917,85080896283817785163665322033730825014,23319494968659057617720,2466273990020326920764349262649,232513542619161862335345659513361307064835591373349468450932666540562609023802,664292329748109851069134687919590429305659,2466271563903627561578576096060,411052931922660649335401277,664292329748109851069134687923989281123134,4040782583748739252703300103000,28558900518836120564490359022725978,26043881727983313431868122499689310,422945897874812338862690268968370716733977881204525876070579612512,229719372687713364970679137,1822468996195931855299094817634,25962682755250377395123677681920867,3549170796562000742,2129479336930903436314551298921,513810151120622790387411818,27156904261108635741036,365111831775401148487543662,29856974723800339790458168908753775,22433835009961551113072,59262142674251266316006650421220806431735746085369565633719153,28383162628575065184554454075095051943486030177760877061637040436332112754,3763492480381300654490329721716,2416677798529620899475105622903,2337507670653596743769121794937,3464721778320722440669800386881897643621360314690389971138881575627645,31436566948994058136448,301057360662522765765618561,28558900509164714169720502517017475,3464762924773918233766151802179580206486854590899413748425439963425669,9024387426292149115675112204876121785485342576423749036935,3179184781838457049551477844872,212792345033652725940267913,579274657343784501690655370805927760746330578144090486994442529676,17282514680680630446739420717525902,3763488853161210035821440052111,3464762926782468156513873141499488434617570036514161407725499724508051,422942081519589799778539931326427853006418971942252884282760932244,304682955638128525574450069,2466261898547962999687217294231,37193103907133142903709,33059303885337755954080,3763492480381408787072150285217,1881890118967272017603240438690,270825949715664147240856491,51629137999004331044669385118326111669665761729456796815764400,304685907621590061551496114,4169533181028651826599611378611,3793201823100162274422406065076,28383337859994450560935773047239065237958694304163892843186748273917864885,28383337869873906245542278562286057183813364966439179423298198237066210232,36749301304219057400765,51628990840523216631384389723608197167160678733809397020404672,299836627539363550102170562,307103759260823717947419589,307100217017453055457536966,2307781390870665064049204210631,164839119984004684795064980793152121800,1047153874205765278145607529688455269001440523663229235148371927427091947428430444669549358025,10304672454430092307594128318245834,31436548934595548851148,28383405301008174259629852369473516911775965504149627007951779083849214925,299844891680750355571583951,2456268906358843221427883912145,28383297448054455110653477032250763222237333892523236825140407205509901269,3464754694839817201255835511410247822700337462041151818615275341622230,5709671416650406791040807536913847425306733529,30992789678531565876379096182631386,2822658041669001642295201639387,270825949499359412725263324,252571494337902819915676777259990658014,37486918606071883738080,270830672082056849415777249,4107749086650346467,51628377710591225010620429457240336714527210048371180560624612,33650104057087244512229,307089590593983898610052070,769330818128673287561848487023209659893779240238623720,422945696222829289789092914094125965569990953101844249484711078890,3783299521305122723869572934636,3486222926243858164775181659120,257528356446190115055905778,257528208872217734170651635,297423793973223808626895860,297422760919513692418059254,696982703330828660862397584313145031961592,232513542619161862335345710393348246073791554828607410719195754255309110520825,2525653999425120277486674521082,22798696191399046164036562293763070,307100217017585012958997503]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2394616939132335056472773858686676236228542041096896560909512122857926922830679411613642356335725568115450190158719464568569354236278386669368097778967256491123609213860490887767126265743735779016559551104223161020118607346916009432212134242707622169922418479968590412934951773583551528522372065195879690461168543938734449675188314071915794169462762390241119282915343607435382250185761631918901592398749068377221632580310347167297861282852537373978789751639344448739174522989796057680296126001741987247891260300159676502054530577281305624297612952629175598014381429417191899159363867930349751195540874469090371700627918103123506614235835069119404406837068617984407111599459392567327956057338704558589089584561308535279323627932318054528767487820199804767797306402729212952865255762994572311125680315527620569045369975981851777139075521577236676716409443295122127768208638844763698192000435367925747832593650296048481630387026346895372169697398590621073287775939947669166386325391419598960907416024332977513317813344219978927957993966595436935015617820137826496809944231556165994740179823535795978502530263632298659606225774861385180914740156166622523039258583968441053965207575829972871993992496652311772429868381965325333050300946547128955058165302545452922819248766451271903960677266677562204470572012249102290318470630063004569610029966541932463914267128802702799746154088309629025878081965132809846159366111657256026042944029846798099239003746573661379912096516567143868930598463009162269546841216568461859420088281724379806509201032879108913056203064531140267944786229921566597652878183805814761071315371917332393697410857769040025730649632558672367197132389840751411912086474135389945760120090855541174888992923940750646368754428377618427958939748445232700889736922978860367858820661901224640347051957674268311278479942185614785422647637462796485914416216748239701182339640304741370497583427611238033761021241291002206370186547330518871548826636877856831583566713534651544033082546377711147370737161501232771280883164154425024648368665528527236299506108583604470684184999736360281016868134225297035530746075747900874273463137691702950088214401223592199949930223357852347045049582666413509376976356995125837960423296468934922703122846963283917889407354745887912449340109694873664667353787857003105001186807481367321394022760209266387056642829057141352439144788582950234530814551027163313829365285532304002155209522027461377889214441984103711274594105313001740984320827025783316939678210617143939412611854268737591499768070417303884504114099564366587266997065601446658942615432965787396630927847107438679584646520129239050899691388655788463974885428611790597169595738703178237487095207084692929945810556056090601734064835953821136235220391872479226935981510181209352061881819934138848648904797734764210425275023945526296897198371330136922177761175222397778285746970815963945548391396190646863342652540631979523308032706893646327980683553290421319710190286428830947452108569666143616694553698216926567278254844377286723024540561109421115630477073356304828899448751174049499863885488428069285002764034783999128886008639766567681578251757648550240361000006243361119799837022733435374448826022037852155209635855299550991541991748054438552020821883759481991859055279179574958751055539890939859144286593052382582757737330934507857073392438288579952017946643138612657818325530072488110410607536464120129020141174528863556383887624976708393883555491539785984903676013474457796770174495543504524677611996783608982977832430839549872313329787765278162942998813921594477372922018808525613620736854058773154023470596501025198592138918495357)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [217629671319171210910772224,51628377734539756839776581695853341186698179451026399707966465,459410260377588336681724930,31731696813386354174980,27747164064665387052037,36750166096499361033222,34831578539479455083527,287751354254497071139171336,308307963849053923833490441,499298908349729660140629003,259946208121448173377924108,461828407164722774384028685,221258367852090647583960078,308303093242002159461673999,259946060457416992473525264,295004613916182279050865681,285340291827831633759874066,422944692965566190645282202414499536924664866905216733028088720403,425564321925098646422989844,1257880076069948437562737536021,6302367044865957308017572740942375300874994810681778678806,3464754696045805464966510944498139805115936348834406589368351587740698,3723869934872273547237672102939,3644649025912980940604503010332,51629113308450840637239770368742731953159033898175076112968733,10385802025136883935279261779667998,10304672454427731124352693495114783,10385831759876785952599403114966048,28383337879748540895408495180897185928968168135536461820081275400195845153,10304702158946406058651975116925986,10142413171556249846133802480872483,253908023169185266345754480522927451173,680645826567266807663659115866879775747111,189998847571103921459310109124212262356811815569397047901146396239492871842283290865380392,51628990840523947605384737714898896415426809705666521096170538,51628377710591225545898208571175980131528089504792667261152300,51628990804599504958532214253190489156837896404908375713164334,10142324030199653918879105344384048,221259253493999756571618355,3783299521305032704646066973752,29856974723800339790458168640318521,28883300218163141336404689796869191,28383230020207781811254027473823086404229556248013077210519838210087365705,164841553883064269349442212114340817996,4468072241212075086,301058835699517911549029455,2476177510334555939558418132048,16876708004474027545061297603488849,51629137999004331044674838941604143277828877079852706075946083,37488251812315718528101,33060024428309432413288,28383000808003157023357619336300596790883035425729712693435749283402034281,30994037639364643941928268862434410,276871759891869938404863083,84415795448678549124482317057082797164,3109852884902137712962876288109,9024387426292149115675112204876121785485072290073067564144,696982702600533162113296851814684260576373,36749859820935689579641,51628770170146624880196517280133179463861207423225052983110778,28383337892913782434881755264799536936323322370586339555591775597209496704,232516856225867191861241443515617859683321012960230601858852635663812456262788,9991583289444355377927523344218536121318911112,3723878398533872721526152506509,308310325320560923475487887,28383337873165919941724498239526668357081174046051341586589414349090499736,180784176036588914836150370941794528410,276871759909884330202279068,295005056854212828848565405,51629113452142761649594748070912081747656415143514932975676574,1990845768713845480738013850783,295005647204103772118822048,2416720116099134423836301503649,295005056854223827994553507,252573441568038000027763231499122257063,2971186666981141018193452117160,2367221859996695764190116359338,276875449258699078823488683,11062432898831980218331078271445731163699850417,259947093583189105867467954,2456305175609279303395256872119,166173459780896683451999504693614685372,299841940598164860685462719,3464721778320697878827834391616449790825789012842433254900493390589129,1372146124404754448302574346879327861648596,754345309395400682593977508552512076391634971374562525,222469359995307095705201886,980108931290323318917021862390945226206431,162184639830051321607119529142525275363,70455412472758985807693058785398697360,6302331123711912283050251197373390845471887776371025817011,30911660040108546434440618560204212,11240904170040872927755462138354692151061556667,1546370693509470987077466575958852003048892,28383378326251564064235239478269220172743577951576301045856403128879328712,1742346751646820322385581551928058449931721,2297893584083135722607916264907,28383270468362135791397797153165839039704718095116564832085415003373874636,11329998273770347425973915544249171401065803224,51628990840523216631384389724581802345737530329369861047102937,307098446670588099741789659,307090182313070274271423964,28383405259861118265865822468384471443389432761430940467229672428495351284,422944692671216285069097398045446354925761563846889014013998837246,273244834823031467629719039]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 72900197389940227793504533372634258961291835294219069374760904454551455844291684325811380704234105739599083873696440271695414420363589884380990181887490371383499059757640655345854879626426546884149343678818623243927795778203852132051109203777992700638147262563054319529011951650021041654925543862041406640782363221874640826903765053733985466349489450680134272075489155933765528246102872849491822819061040593209433704316438325761102369154330486709099767866338213167691872290742139677370726562759353739234049372507424786646135597981737206936697373605550181618475900661737823651392450057743601809063346661330426527838122304971862182398216259418433577857828656119576329180339370715745845991035597319095922094797813324472013726192911413632058641719073186668061027935937653844185606934503585589770493727436172873069146837650903612473829503859444761689476589364899959344352747535913234119420391966972154486866275616221335740484394247301563540552062557221972878681480454099202134313557365505585033732598235075810941131178796042944925020858353405414554461606077527336175568907230000286554895338911146745964112630216181406930011788121268492647808376394111279519216957633606852903162699969933943969585184993096514186203091735415434898339534896811328593810679727416050809954021613719803277989211518918002504610229577572083281060669934226853373418993664376229239256449303706896131353148825745213034593503686807038078771788870753060217801744724717745064722787845554423028231506684024830337086002668138701257175231489195471844600032588627706027392516377979576148809493998980843364538833482164876582439890574177478956385191709149414967814891075662420437148763629896721025088562566524221257373793198641463148141614238012324385277003006685537366200794601855825113679771747986648797785380686197062785703857532314836827520964105534195273311183679655879391587132871660554238988724060070022618062931136048826402344249711753365020106861693962740185250710850045854885162933510041603430688215042630409751552772289370164988764720998202839368475962038482465608013646978762893507723470531521004757901558800080896063728396791592113428338943761310548430401504884069753309486315429344763975612606486181841156586536566522415697241646385872662643282281634004985308715848559905246862764467640581152488941345614158995306698274531084328234897395687839910276606204606084984501758820860701212543298888262476510212193700446255203861582658014533016015660103264600027095584340598893676493287262734540376768900781704458530990427520691186238429332038288846715179344044667712131650918699516246863780668040419084051680473907895832064232740614267240806385629323982627368254665045871614093759329395943529620559520909555459474234125359453310271622993287744902028685250188388910767059325405213513011456894662157481558499834303695656073266798258123946796654330234856284229838301322772148987564240031290310684428889323833862648181877776268251906853589764475122293636914208321856748353188866855579112242730167508472570286371456445813165852570529116022760189112482183454667578902301070715065423172748790780537030620322336107224378922015780041427565058659436256726077126762409302163916864359330003162463961909567093289732426283140261446418192040918594015179809189912689469005234187402040817500168259286148768650176989478846740867428201531966)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [11240621049794439315077403641923938325198450239,1822459324789501063243713752640,1822459324789465032247671533121,24340010752750362258767647353646660,1731608405556175752833031412913406812101886601734475257648743369902434547907321185580469136968,232135009168210984311369289,28383418772752176948753887120171324623653129457436872469026997368392167004,6302292203923310161105539757794597312828989187650036870763,2069125490060475883376072430736828223794833,3464762925577558910365654439864478503405118495517538983548543183531670,3464771154908150816187229274695098644041451337034345519453501866290841,257528946796050267701948059,3464721778320697878827834391551128205827850162785023574131178071010973,1633459053337307130632313672755459929157279,3464771154908248916855760468701216138859368775526440910962234790162083,116928695452726765708224000588801515248752649875115,232516635369977510134318599313400894429543389087149312858910470754722691591876,1372184007889431958353581446328524059356870,2525695110135119783458046684871,24340010752750362510993420037795613,307103759981456849305907038,257528356446190116398083935,20121695459769461616796554863488868,299847253584717273750089575,769322778442371264257844662067541384117612949013966698,20122052021563315725603499058966380,256321348637542010306768749,1904761801062277805877778704158896590082579644456491359268145644608554364657119092,301049538378357579942178677,232515751609366794544854798914036923678619833889738193795537930756664694583159,299841940273905687514197880,422942081519589799778539931326428826611597548793848444746787630969,332932185994165524048046777829231628959242376777798469897340211889738647777148,232513542619161862335345617602973953589573915141899145461149687671473894993789,2416739461273719729719708135294,9078992050567766101482594568086297123813611707320564621577261220746823646919964267062251558743939,167502525002367305317672434099403534214,92815345651792467348177971924227897344883363327898,305894243776030252389773212,2080014525801965721247528984259043729518493,232516856225860607633227052756866100896717542488864631364528992706531215978406,1546411905419347787575871218037343757414314,17039478995369703277633757246130580112525832107,25714123062379106940205468937578015969137949531670887547482041,183030554718511271850394116752488306962355721862596016206643564661018455614256052477046725,28383000808003157023357619335586842262141748533534913119480795531923632070,18824027328157957710566546867761095,51629137999004331044669392429891414585033749799537702748991433,6302376021042211088395209979874401110697296683442334248906,232516856225867191860996148437146349578304788027765395735518748684125868568537,127827493537130698020192959497583748788871290080544644847431577798555844635662870205870064,213351479175079764938546960787402305523,232516856225860607633227052756866100858605917393719523456631036674173176295423]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 107182637200619865197827481500365340129717691976259632849283249764683093409444212360233850023255055086357834856757544486417557698781016754473284942379613260829751411647109165640414369607450376169577625324805192145224016805678360385629783066388699671344836711726241884016452359812600052859152905431341322792848200014840174730566511285239272774416758862763986605490409246688008465763511841190866252125710177412885605982616729480655152587022605834579975943050461875680814505371911373933437150384671387284727615159686508698802678505531530721131564381901437188547581661077899779288673869408897087766615788661554850923829510803891158926897064013121493306064157285709696521390818766438631787800939176776974388325929377545023046210104369850749899198272053811346688472757779295117322124069880966682197078588885784623591562054430470296213086473792391227516000473572632829023029371409252067086451081277026721349798240572682018685210657404885022834822031980301606647619072858055694992644230263836660180587461800020639590520265940897544561076862364224719642497136501080178178674114241225554013950218494616215570243549430223139567154175791580505185215078218522525528804627882429943596491380249991852664001208377170664919008856132753181114040871337934557785594319593418695969463299770344795745588236179254306484573031054479554186507998898601159437073893628594355079716686878789654080504790945009035957415102205342635531298468055025071770133738018217375686574060182413062826145202665573074070676685372163480169132133694273417115416388876692827855257675514675451890594256468802979789858215982758592719578309888595789545848501568375013118854941671714435358784913367154709666612124222365915460033192742735665735940212199647234996245809451042115361595155602911048212079399519226343500920849061608831960697470134097164601081918955096078467902436672305516787495679817498232691524575134169008304323547857415372497956481008989717199839411532656079579271181217867790981499606756836615282397969942797122432189553392164114245758468894037137431951334082534941396862011158964836740755752087982042757599748907200954990852778497695835092964594562772034939361561892656690275013631104010619649331760219464329723563229344632823588362798395695836556537967946750873128196278870794572667181651024485875719352719068239024525122951133765612654462623872081017921981174012243846133868189434557152559455685012949588042540867040733685739383211846042252590265594024190803396438116299492222625039350104004278340950255101553077260760861863773968872133487753650957055304212810367297503939121817766891845910065657502802415368878215432331707124812518080632290727843829381287389756733210488147944858042354298108367173586992603670087914218649155844274687999557748861580162515744561537321777383508280733346384229141644568915551926948548564400652942780848156124534813047536009306982174064375800299799032005889233650035600760725168820529330280577248049063814032882152375243092267111838515827341710794374865053184186458098884560762)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2297839181092961383599183147009,29856974723800339592255804840259704,18824027328157957710540156440850553,51629088884306447268783042854792404838648040874649304025182357,127825671862579504852577767081884101716381114130834620993662411261386554157546302284705956,6302367047423585173346652847739402631224304671917946089825,422939670205163315286868720968768127908936729293155556001648750946,3783299521305122776650426036581,33507798548936882687172607150043500,2080014525801965701908995551081076813115758,696973397598874853084529533250610395656561,6302292200999905462141124304152381321588562389872821055869,36601799290457907310975,28383081740505330891263760868000487114765068909245749166175631789058863488,1306838495002627783661404677102453683696003,23041778061239888141703923252998533,6302340103177972044125092206115952275325805619244158071258,51628770125233946985412859009540398327985768055472926378865148,384499051403863575232263809911528193078210784516785519126070795721034084594175]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 724189459374652685039139934055774491169368499326341748503447290816885872439761426179152617678677743616152201241347901654710350373344187046101237870216677364782040798955799217891671223737870646298351452459709229784795747038313945398752962937484204740348804133419282511828523958311895206386090727654813440522816042832870993160739250288405641521232484756824961567612331467468093086982943476062512704777307429304716122499383294134228812569813026171035635962282191579763229814203498955388471798644427446878624830450958927257963725957132413144425862119596752054832045249004443398345361633732334745557593130361925280705601632394320164859183779339982495670301519803234990438100091573645845998215386713805904360322842986439305153129305049751632795654852835011023460327842272546127508107957137024530533880116885369121149868870345787628062867631503395171011049555451993384360355018718551294699178458357653494062837582276238750682155054995776727656944813906562427378007450643888327226107144242512769214594886374845666267078667306840230587929250292314575191004565966950902310634169298968866495587350684032630694235571916374909727862240527383215056020343428594516401342865372297897528137229052096846474080116658522919387870220891228479454237192989951476681957958985151934332355879121070422088889695752277416600952028964840517532068422766416009117986269213224817294291558131512081861362100971381225654090509198575577061356654652481033122256183587765972044466534233586277397198685150369346785226425210883025526543940377737260289711693110448939450518974018530520798083104082555322288230061047774271452905801199155695626753611852839902799171247401877789213864440190744853797305849747580315298453160138527476525538664842902173707728819050854643217435948863974147840377098372175516989376540657255323422162266848950338462104569800187297164741202204347109703448783042567276080257847316263572266066118588782618381636301374099684983374878956426078578761162458295849477333534547965438900939203469589528249304817411987801928149629017803292731022334189273615663835618674623388559694994457722642290115288013405225821411572604784493019786293450453125601853310387504269285080095279882208217204133622452093260932253697740942301301557196755806724222439455468415837041481837554115821289755839385832786083249943148873193448128740054411475030097506167214044164041108461418791946789155060621322594233174555890577156588416766488439808871529864871228211302309098746843162740500322212830772268887170851590277358854373448971569809401701383094227650155013580489681732389260228293334110884889754619712264613354513316736706459761023305239358415146571638324093686069184683992775849829701253454757195247595218512039306251307081822022454017006753922703072592978131803677454830221767483107195458219464112488342779690744352316115438787197295034655122591387223666)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3138889131154653661585979077023686343558736944697031471624,33060024428307821408985,93911471977828523468975178473269812652924531553257,328834907061401578908136427,51628377710591225010604091915132828111463221570422026076173292,37634672962157171815406,28383270460132000945742323537106128927927477589223313872741935481059980281,222469359995293901565768698,36601799290461129061372,20447154954256502023191889649480702,2515713000344213686165983671295]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 16973570168749104125206504007800971234775377193493847478555555906711751768120034144196148527168534520151889350735195688427029540735318266809839491411544431549092716284278540101055431674101254530773348711551773737494638872549080072513998046085679355362448364549248297149375458807915121518024601017550366154262249528203561445305388809816015354499321155243604668366714057877220086990431425684973183213556305785976604138689731617495575398639555788152453162322070208296869527644061922340186405328759823853187593021169702178714143495476958490189109218712044174897311921179636534914655538385099220059064181028753525529654784876270289950715062464905144279142279651671006519978460530033068389879222768990592518009069116280147035913690716969472044913508603920437649023502926085507939557019886679556191708140920561097548699322483913514415009212567126997872935783141180504308190161851780637373883981240933725064951415861967887221947696729325350557327373745057329244240428248305417808168161610976799767815371413801352720716586253155974557684810941385904303665701019556141018422527133147338549850430979298014822321202815395916014102054118158080068832816868999557510818617888081741369127294591510752561065052866694636531896957423461873274934092634783163753138182905708605535540617686415052518769170042020809747492422276134576127273882241863744052306606538708536947865468466957349092409936983640976972660548543937450966341344498322434614005326905001397694983694451563916683282116563883770834885810744760563145002721090238072593731059358485864449957379846738646784536406873094168868841334422047845798152651177691508190312225291241462064758576980957264425851053101889326414097794913244459925403072187878485200740932649838476107581842565917086879332780380978751874085390332154595324852772711909323939409345135628797275623802188621025741625934591828202809191343562914438423286669236646518613978501563194369980640233642907887368913282542156427814139890333668781594039159703347625607626318934304905636469733320483747228940825563262606708474142916084985428284905010183679705105654750416649567841622749279788921837639962563843201107523848910100212329976529717573614797366048375710492603025727611642251920261144732793593598152019578354245321979465013058984810788515780426024557870046332332657453630300607655030700829423183818644416577724787309419515105021610000390746754483694337673627628733884071270166120138531186406277622513476366273878728801310286012825678887087024903120225267748964566272213432502122940836031296384592387786431605194684528332773196956708245632625950787120427119650961289824972922866432100161736922833374955409137535525104582634313256121917754710066367846223436532020495000715382846195188345736618865164970131664757914454845507779464359736639588)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [307093872112330767941448704,252573441607618231214372233678394143745,307104350853815922052740099,31288920815652421907460,14273859983487149430088510849008983804881056776,2060145021258005580073203577866,270822407454404444525835275,6302352075799385058882462744670280157332482606883652678674,25475964284228668315058909844976659,37339579102378276303893,19797929608717460338546900405564441,301058836564314606005335066,23041778053987071111786897221497884,307093723817687866930770973,37191446432922193015839,3464741531808479636784970479086780407566305308677938062439566993175588,6302385010010440304741216033553454000556257340604761453608,297423793973223811311678506,297423793991242609478186027,20284846164660682256897749648847917,2822658050523853139839573472303,23319495089605336675379,379619974628471217819825204,388082455365773622042768437,213349856354515998466567698872810681404,37192094951268534367294,152214456206952561939174475619862000707,85080734143383199721626390246577943621,186110094350560027158496717833534420045,696981374102832860234769138515367879947343,308310325320554328553403473,1434214584138876142055623532103071769736140756067139772736147230850759543340887429845546218581,212694654236545365822210623772311434326,29856974723799454148540266781783134,425574948528828354851746911,232137076788919857973081185,1219712913869658323475976008362597089588323,256320610803686895212606565,299844891680778949317244006,270825063190952745406739559,252571494337873805696006026174830359656,23285474029140240721545706242749548,1219710258334838891068355997659837873009775,24340010751541436493220407258002551,28558900509164714061609924083758201,51628966332565355885834053706694025198382009862963544379012545,1017791214228106744583190388724490879445228463275685314,1742373337180291664753358315817116812457412,12489680591534613516787882594708682994537510347,18733976356086779686332150697342610161338824146,14052223921820247976538989999238992286775194091083804352337076996594904644929708185649840184767968,156690122621739981957967683965693280472449657199130567297693576898295349230506701106840931209940666001116182720845955853523484186958605989375]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 68825349465596161699622775097269873695075565468447797005544928997093846361740107271404906865462790183317413237058880641855275759960113397148770120985607105820628277577839540281245883644182237848978785915270131638333690385242246956491338513511089667448478635914175041320842294503794561876895095504855290158348364485135475604963441646681891997378905315634036085578287187500372649587003608526448228253604351036251596068947057592867655826158658909966379130360007901589842216556857017966390733693610185261984992989037803013866070388966179955080751100511868621613295794012250475841486890394413850273375845110717555323016133689360616891746685007808506495624776057307634367993085385026142652330069277532685127893174776830749242656775556144641173046076690065842511998739648650462407735260063203648338408675512417832900720996329512702061402183655521147000467715737813841740128730532678504768763315359827063877671253502778939728302880027264888752415908330216227893126651309497016034360045738044942672289417426672654537526359462560459212490845878121258411531348735394451256533391548577781739251076313371261396430413398499987897195082043216486772577178211568611683780775484641175699147931273563509420079946203958149821112812052258845729885710878863235392432839464431853191654899819600944113851676984146870054878962391810041804827500660875766584155748337246110453512603209170179201517311811275633997715315591099570400429796248993985922620885126749712264513592263618267413742235497737018827643664891040244363248549466436406118235585802281775086585995655630111402363017135954754060374111702035127194222709703378403342707289557798822075023205647275624672633674549710194527408335331722575158603471742377462811641862765786901227136881772391795814484547803404250279274056093001017052728351687722653308491587075980737221488664758742043246033379321171390997143695279760622423970862484161419534182643440582218199838126267345276367684363200953166085170432176286327865094526265014979520218921316367264136927751375149604514170115444110985219466690341532769992057372722686941021879665381639944480013098927749394637015315357381772587985400497744000159642633662780987442595900470584755306373343167385258667321225644867542502262287954759796388000806683900691483415001933660270657219582184727110886856191777522170931637816383635136663050455674767018543057057700216132665666604680454577052114238551718548546511025868337610781673316075248307084318003181543748118728025947834399175819900909155065392157722813342082179756856713769095348384806768442334045555531131088206390266945219483215494958624684205803094880646522198968866534957673248207494861324356688265329668523932567814727497700592259242504931919985064221480340683103983732734197834184648370246215157975706665895488534250593995333092361824943952866419794151798808528703645356716698698638821950874962483517134251042313854176048922077049288429105743338157966915013957819814978013370396393191258078791070915311415613490224839807593552906795981529746735291381114442878256)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51628966332565355885834046394885323420718374275014030617622144,2971186667128732985183248463490,301050276248127125394175623,3109856503562993133414639056521,2495990595001978371718526416523,2638439474725631358392976668091471612378674796826803822876790760899632012697220761,4103816290599479792122311665905450514641467037,83086648750900355681845256570205648543,212686621728792912561844270723289233058,84415795537810231953065727845861963427,25962752096817538851017276697523876,1047147903898251303752317067934796972084556145301475561256672208934423921838377298643063617212,159656362607251299669091151089587727492601886106138225302696903553156509991703795206403781,257527913670269359289579206,27585225986601521151314490605483719,3464754694840332146696695514005665888325630133725490313199505859065544,1284127959085864535948227415447436523768090393555318478,92816461081100220736602829895634927973297193432784,26043881735236867899202532417648339,5709682289066254707347074467598609004345865940,696982703330798934589404045295049274865366,16772011610451488073078474793501454906436499160,696981373615817339209939120385329359107802,1267801728500530170732697532124,226096285172231957805479645,85080734143383199721572292067951687390,1388518230497209830032462206716756895020767,379621450331966111025313507,19489302076080480916637103404490689389358315385663433172286071571857670119413996795635,2525623776427347999349089089269,37488323869908682716920,281709381649680333206664953,1328614573373760725557338478020887441422076,3109858921119466405711731144447,276871021986040802896426754,696981374102832860234769138482382531114755,25962682755250377431154673724077872,46773449806549502104435078530350984275945426695987,11330118039870736900258375333520554983353333651,257528208872237526721673135,83086567542028948170751430060726695866,93911471977828523468945425599923277003308841285563,308312390509119293929666492,2842463878094168635925999826882,277154422952923298767151708064971569120,769322778442371264257763532414617306417289178093172718,50021979104762620063245271006021423217379998321671741397776383]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 34210528138021659194654039032344697184120548940799123865140509047444815766554700537522756671524434169779271792317479522527314367400425294439497707456246424333009159696563616723956259170901317355552468475743739250804316263920530885962110419210574333060541398617272600310532465423658359901059316959124094041912999433228453587309428390303500368464408651910352026266376137035259150098210323360564380105404661577585519971976827463595936444061511903849743453714955527410810717229091807325226771103403820920731961465665169582340084083621114868658933283952963532200421311983275566622563936051310358338473682785048226671822477141180900327110834115385501442928817953011810884623196480291515679084843599054335277696762080603758788658217948237392261242614922261210342656359002628370472631877208030921412939109517598483702983662102734671003568545731480434349553593393631169419521654771505607981404020380112745533041968735527901496057091536009699139618864907602241850138620990546774478926578839830443526585239909450157116941919531688101828947177236134480315276309038673136449996910565557571285123613147598186720477681763636918538553937647692735721404189856791267462177431224055035639803461804653633009655041356613857111381928017878941087947931898605561041651275552974038640092810546152688643555221676497142698130672061802930436896701029817543445132038519511559790270714959771679306929030157438593964958028709300434996747257787881283756917857234453680617586690911465042222061522515686144730389575489259637874514093031386944980359632483694207269926313491702439361115566397234485094504783676611426931746384393208979909350169296345492953247809006845356370308912841885113986666743658182906246189073493831937273222942454705151933900419492804188915512352556531304352303369890185312287217068720256341024119853450704265348738652990310405565874589435266503877717576750523295081512992503898115209573721845550090612628278302959704181476930636001296578055994756854724731502371528302940720896616849843063729918837711790547936170455039981502674346277289645709497917599090638848073121278672075644165992478912211226700132018328221742410780509425455611942055995908084852917055995848902682429306841941905593534467006317063729240275328019946690797096034288491234289598216185807955446977528076671929836051700343872527909125679183305005599433169886497860999307242453480573387742897486983052391838452115137641632316152546200560503834437983022868476611847597627924244143457490910837736954433702269819456536256544966769346375707540249929423585002904551875433346123063350040292087694700065371752851538233009464071784136954815333784702485060102340859397779005632572554936752504921852212181950649193342540747467283367566618578898617029896447594571357819163504179410664869445861389322630630390345674349311754782679616269756312132104598875134171536426687042856675285815244459720996453349580508033679274962001420110802980876226579235393150221853610795091064105544121129632803895571443362983192610083451189952167802906166212812986679765)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [459410260233473144847775774,25962722369331634563323470496053280,84416120086088958432476980157497260065,11463802731668520931267750966863720767851575330,304677644146914148392286380,30107896884559181428909,304684728561435147316410542,34535439787401395222703,34535655960183509006512,290170534095339424681736369,3464721778320697878827834391616467737351041518490295947961002778310834,81960142549409503958036864975540154084843726035336246655891635,79750602738553392329166667098571055506375696918884906507352244,78143664694294402053624705006229892903853493925102113672050869,9637101283743151512621543707568365272538175385645602715830,9539021569127734625686609497830745484786576081825852176567,9833260712973985286491412127043604848041373993285103794360,9931340427589402173426346336781224635792973297104854333625,10029420142204819060361280546518844423544572600924604872890,9735180998358568399556477917305985060289774689465353255099,37192960029468032153788,3120134565952866731355031965736592775108039002560452146132763493205921958059391165,3464721778320697878827834391638248467290012764064954862619553276508350,3464721778320697878827834391638248467289844395756098097762256317495487,3464721778320697878827834391638256443631642192711748130217225969121472,28383000808003157023357619336300531448692244976112453859870978222955608257,82161009804941877742479610237082631017668824059035648663402690,23193218697644521662513441055201692182228004830248663073870409697203719707309972043971,671417487764762656424237997884942746860396721178194978003001718980,34978377824552023931077,11240904170040872927755461695542744796490021062,422939670205163315286600877885527403610881008700809277410550134983,2495990595001978371716375034056,1372184007889431958353581392256735051692233,1306838495002627783660961901197088123173066,422939670205163315286600877874893579812969990574343698014059772107,3464721778320697878827834391638256444199589285367396569022918613711052,1328614573373760725557338369930098065717455,11463802731668520931267750967224024133084297552,36602159508052907964754,422945697718682639629681584123881553895071045608417484120830425466,4314014412441109861093659898262580724322159765318776327207559120730517,92815345749792458738449819378275060317681514854853,51629113404235101122999330740272424029266343880785767479818695,2466273990020272877568820820424,28383405307587178401082093983070776290249777443058909173511399288230820335,575683852094570804804901401852524627985294843304015218462755368425022214927893373798760277771488611613181,92814810183458550925817401734907485212891277179391]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 33336034540087989955588962297911173668221835191869645764988051599923715500917268008917613483033766779053286121242462466589491681361284907010974075698548952300963082149536543663630625820140409432306287933218988155650662056809674036252244703528853556397581827150176857111826947195534469811574652693014791552432124327149578564409186590156697491396716374616622436132535209911790157504829650451310679087121110439599504990716681231603047707173253099273601699199653947738167418017845348065243925961132434875596706797056410913339919811612840461732454644044787652044742477983533788053105315311585075712425284984265657742960249090111205868173082451652591485312799560737256379429625012496279754633966326287514036549339848042832576330666371625884469165857351759172394557037205405952485870317334606613684366039050019561920291928325104624531237315357114042841429932535426698871349512246129902436499281998947322574443813993150764052456228053324815179361081729638808649142216649496303146927778815509802966940980856295061784379998131705101552112794598588889797875640339687155480849903597071975251847568057424170374683373391552800374358696214330994772535122826434325566121420019100573877373358253049889159713835296486788865950036578070019729506139804373167188317878928306436967868138108224540787189531404179225697819955047347399862548403962578195564895844658526264945483604187376240128753958312672474399941080498750899305573597415024429520479620217793719437620422149602552698740393835881186688553406857117981538617522164011341580032693847755088533901702653150250276752298270201076721968736562826032864414617961667744113485197107377500292831655069246791679975818513643382010707072227919214262426927873651373183854126722662900592095556768533582517473134718984292473919836644297169305446493578910305712120816558120038722227180035628133933439459875550551410223739700139182281959853761900310437450734455998377569840008978206971176747037466951491807292872583743240544259218843333648114525458726687586187623419637009974638920046359758616279277169358953613036836497102188521869973292252260175443888011274134764039892637371566003898511838462736516930425962733659436671798500061645065207599642804227137287323171694444915828178186691047445587791552198922311118924747902151059611267060028961350913342990704057204075356380756223257382850500232476946678623664632003020740673086567376308621875493514538207520653716550822073253186755352766778733678954535829189812033374666497726571442780828491014264636457643721975016942512806199764130542825917308649640567139423483414141100268735323743242339012698522948863635479914916342139854905843136604837512416982072292312724543609129850517190495381368062345978421641892512918214711246999251862446743137965651602410493004738902785302104197251998939923772762986782244014999928275877793753230458652114628315589748635250912151700425981494042900941206810073056346505302231097835565461480130221231425671394520017655496882187440886433351360745958701630756285373663474765738431426169516399181117860087177613799594032076878120246708302175531866235053264631631055129022383145818407116)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3109777922941762106782305303153,295009336624980509334485652,6302382007352917595774227556135654188728123292770419260090,25962752094399687247816815367076539,422939670205163315286600877882869596785172721408087918099801717436,10004900213550964838627546994084491465434917035817643195069,9735180998358568399556477917306037049118018950313329212094,9539021569127734625686609497830797473614820342673828133567,9833260712973985286491412127043661673163264580602522155713,9539021569127734625686609497830802309908466669143270537922,9637101283743151512621543707568422097660065972963021077187,380875801507918302167362300504955172742680542304742693616918074888849522768580,422939670205163315286600877885528377334910292837754484173154958021,422939670205163315286600877885528377166541983980989626876195945158,422939670205163315286600877885529351029253197057288325314335128263,28383000808003157023357619336122125487768451689981715579646154274521627337,2786653348949396088535147528911571600624453140503619959553633031606421566917851851,3464721778320697878827834391638248467857920232967201634490079265864396,81960142549409503958036864976189300153857021628155845829638861,51628377710591225010571396226260481210744387801481311613795022,2727367799259890196478279184587125583922203210928976777294927308530328153846364880,135287524023171754203477420927379982528293307234653299359940520725209521337978665585654482,51628377710591225010571396224962575364419537659225773283883731,422939670205163315286600877885529351098582676436449734708734376660,15603719709787537213449434458237841309376897592864565003733118679068194976099008658134,2379065194834043080644177661680992357322601766975793461034141168377982191475145432,290413231791265024492697468466918012341225173338165570332121996275760052714202,1742413216940832195155386025127122006194908,20446481443538913166225186149612256,20446481443538913166225186150529764,37192095160176280517404,3464749758326145240631595150607725209045759439455060602631324431727391,30830530399284500837718460707814178,252573928623278292400632431446867753764,769322778442393051635708553455609407615634617348307753,8263985279127315095532464771241688244015785132169095166762,696982702843813119293798148591810379397931,6302382007352917595774227556135621545811559521202354273068,3109777922941762106782305401645,84415795537810231953065727845861866286,1185383431360438742410002974227495186187856205388888902,7969746135281064434727662142028828880760987220709843548999,3109834742898240070094595472201,10385792149422749001145461331377031,162184639830034396645680959728705977274,6302292208307815073098247944151507703737358978259856309244,1257883702847407281449993223166,256315296808257802242276351]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 8877601247358406951712437484207666320272649086272444874975376855647020067398598365882487752055198157244935246036136100864463582194465572007209871822306471249642269171107540884614002625757444981469422017788842734432005550870539049256156308111235456536412395324363607254257362145211885369852762926311557318382689608485831362056820088197518319808586860202322226231548710122045890521412749908714243095832649585606835949591245869608269957688885018509021153142695896972805057337533345515479775032607142523593972581961685988887380849037277726043134119827937621742792206933643718310057575978126907840376440288048212832344730015474277120924478666020839593646893299282362548839838239440148567102850882394934812635267335809226460567550021958333144665461687313079743208132227124103019361945511956942181398534594518052804813802670545186593472250069276441847993139350616557161959861365648099020283471223644235192594928626968849482696898248574037737668743710816578199451750853839366726983226062737075093718574316241573501239438063022877067611524079433849876460918129640582387757105049854333046538445689897070904555806224635771776358413784837130357975615230220212933619339567797068253010552826044197929827105345783033748440172090508249951760012261526974705573536251874944635463143997822367028640948405355773613353356131374758045668340853168261655364551180876944817262704397916940090588786044824245729120649865112428873784711026510316293594139355802962890312687713181247587908668472597175776638633639039857588425041504374255310968471531405651391375692543466304647833370792861409516274640185473380887657220547587006401507838032749771669666039117256311801430760452330144981774130969995315822901432135226117624322765481029272472866845214096482561740230849186631815129803946844938844935153115618166539566802059419189445297039640750719341540474556412735573252522239741728868336515950114132641441413116241187206335764781106374493983626901328120842731042454543182232667605156707565679874144799495286459230583261901002046338871802750365822752381506126048941127747019136277222227433322013919458351334901595035493328912978082536332902773707258064527233876107590513689792957977899054654549780324495868403502873622377930373781557519005454077648620550279304592289062154466451635910614828657090630227151189670408371457429046880814769213981408022570800240297011929404553568227256667610214031889733798065196979443054682810008262125622430492506937450313197026291203690788562061570428477872267919631672886479991906613376022760239687356970069785620505688449040722027252916872224477540028035891931438927700516243173536545029987955635275945615344825756782191563913490894494935239575112746533773885364692417663495375469685529899740475314570237665815584074529467083395082772051209373513941023416898067260625964035566488430940296835723610482827566171626160332881727847093007193415519106721075597300243061511221229695150003690135959350241878819108936642673299410751447583546166394362137494231430398070176893657005984058155542025223704061548)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [769322779334450082165313469745057092741374627498343425,6302292208307815073098248106727697183007761699216463150093,3464721778320697878827834391518459769051024775384896602684020521843726,340167645135424327213763126087838330154352189434599489542391936425196540541971,301057655846588688633412629,422939670205163315286600877874893417385324852504377558934466509878,1377629194755591236724185251129220162796600,6302382017950454944800509569280979133704746711621966412891,279812878904908067903166835543838964830,422945697424428518313313451619046872208548451320318329282201304164,422939670205163315286600877874892038112138699214760097956866997349,422939670205163315286600877882205307434591776275382285720206523495,6302382007352917595766251133178504633407882744083397393523,15603719709787537213449439279076458090925109856780783498154213695477548628481632156815,3464771155711325548277544741969601077936278477990905677894274247474350,422939670205163315286600877885527241351604179487445890230586064048,3464721778320697878827834391638248467533233310999918142825432734645425,8999583138742941747544471344273893477274670498134642572467,33059411998117091916980,33060024492088888442040,2129510768263911259776335068345,3783299521305050683868794797242,232516856185394357349848052328344808837099707366520510392050839478898064276675,85080734083975371739830841334800858308,6302310171625420832586843048452750387383736990459135179973,6302310171625420832586843048452750385317701654203665398982,6302310171625420832586843048452758851192639866170445839559,6302310171625420832586843048452750387974032800817840831688,6302310171625420832586843048452750382365339896883172523209,36749337333016076434634,37339579102378276830413,33797732176031713475790,37634672962161467309263,31436548934596890377424,23319494898281722985681,302267762221753456221338834,308310325320554326405627091,301058836402119036642311380,308303683645916501410692309,379611415068972046080720086,4090307440055771812398194146519,3486192698523052831414101720280,18337199978859968013561975852252377,164841553853336783149790240226697428186,22068380863841420268078161786584283,85080896313541645765783302704748051676,253908023169185268706937721962045553885,332930639558092064999789939524429603648704789006509541604379503326302196645086,232513542619161862335345662507978161950415803496049231849649722380348279504097,28383000808003157023357624817243941748760616848649545305926306595976690916,175075022477890154059524356946175753141618744637102023039080472515961858317979421783145701,11329998260472631148445881274816175637263269099,301057655846588686485732588,6302292200999905396800263471657299019576965022657931558129,85080409377202842645930999019253579047,109625290238385477457649492281969434623558860062008,6302292200999905396802257557346940671389615027975452278073,10142403234178928956058094315945274,10304583255039596334212659381976384,10142323978210678118726260724514114,30505942512520507894598563736075587,10304662521891426229021343541247305,422945496140238416756576828005634867229517410986012745940631731655,1904777178815207278058124067695512381032201060191673111289538572947117732789206527]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 175852390775595995003149609048086204125371078147062144598195633027250374810709730204127723001436499805272493107684925526641107015485507861264194525651213658347419629273470645235314425562161420946749370646255679429843326897035029510480905362861836026501675346241813961026524337858477391238621308259277560439130490866543803609958711461241860484082216846894930534479988958951999156511790639313729809431751602773064806890100428624173717290539942029154705584678649149038618274225977144968517759649529506796075578705303185305972851499957622990650182358433391609109516973191261157666085911777948755379893946980399909073483563883511263058494993784074435550936787205857926365868963475148918526835927070904067314626059941255257111653755365528186293558308725997537209038147866728022454706125204613421169109457620755402084868686570006780707231720267697067183670490906442954549229365035189413110210339432002605229323225642013923938870640270532751461437337871237089799604448421363247812924915987558636683463014225010275562493823361471609422596854408987459010663377757854960833436930963269464539389188165973926901996867296669131041355330324653283245105412551712931388110977354621660299859006476162001335558486069912831472704994036855595954931232936781006295687452591653129098134519471083310403079824416401054713113882694600799882569146325633526465917519118624573655285067528878217202841842450780388190158007800040415202682607989716320491501969596032012432881435143168564786633264835206849462832457043427049308305683302447561628258991644557044634018646398653619249187428528336733508455949281231928219552690140201480438403841962093103708871106493864907099238997441329543290989296499773634984134568306280082515980825769780323442594404151684073686889136740090846322470743798242437952483043763776871628996902858839889531454997723632964487615381896653724333407131041382088422053546125082593596335612188745471533176773304089421328329914983586456997152088313777012398697089820767391518464138867967716037108844427773767842733179449651199982486160953669737011244480382225606240830505054387923923260282457798070662231390387099033080441827896665984227749489566490552963306056350205888679513924093442538243904635387592181302584539297007816557461469886460287452785446890772707839749067028036199672207521373750271150686727357116745859223722554628610170036779672655552086657482185357821400341027203611737777535983877974487028506599619552112095644497949957516537573132849483562895709364240647234126684800263993384479155433941443244801944476595533155383550722480738804672346528404587387747875249374433855959112343087490691967800389382005004639062481924503532655684461894710014853559460203044311363488389545056593691651923737776495567781894474837874371577440954128416066118773416394213835687921849974717841193627121710642541773478488799996675868437465738907208458453620453328270440195434389294543591520539778954611517921286233776741937081422774285493734319507544163903199266760036820250089906033420659168067433247815758169479338237206145693052913)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3464721778320697878827835016097230304351778531228939922268041792962079,658861771935435996669724044141352255831589,10519576240831402278487878987345400002708682899363222961702,6302343099623131398289536709775999224170901435838216191530,301058541290275639657807404,1257864355311818869322107764339,25962603507745050016952017342152339,769322778442371264258088051008175451252488650108616342,1238076662218841188254977277592,24339961197672090489566135589191321,308312833212951669333343898,305892030635161947978448540,3783299521305122719464814526110,31731660751601301831329,4103816290599479792122311665905450514641632930,16771870052986848982499217930693102550410673827,85080896194686101006411829217623588518,422939670205163315286600877874893417385324852504377558936345820840,64474454428924465145944010310200114858,104510035373382395821664052612957919237990045499058,2519868375346619574279239979415633873242049134362244140417723351592075121998085811,6302292208673190509663534428410698420799893841136026304184,36602375933722696138426,769324972122243753977886114313079880659820533385707197,298638475717465376837385922,270827720603095223358209732,2104869527520078329881161569135514387317708479799497346476068716872750431746997959,6302307178469086253544815527561354427595002184498008211145,3464721778320697878828932435812020098205006859588815944618082204827341,769331915280909800077863596480832463483177611254218448,290413231791265024492697468466917387833257298732491320513541747795419821162216,2831117511216525507577798787154909949760173754681199022188689521417529402326433514,310730390442896875689918188,769322778442371272234024022330347088226063874780479213,93912497986343528045343737940356615592012179488495,6302382017950231763117969737604318523573646791813082038000,769322779379051575886580768070638570251022252830539505,1812561849104189969186604662519,769333741131947948701934952780577554596436623705784056,422939670720108760897554567997219801983047660217527248573584293627,23041778044314926414897535674629884,2545511824383725878373986647807,769326433623902865610743249629405998725329943044472576,51628990822562457322724943632462855181868642705325462641884929,64474454458637443940432366166128508674,51628868204948562625383483801809326262871352906874734643691270,3464721778320697878827834391638250462105651234096872946059407449046798,6302292209038922752696842380920459061742425922327308320559,212686865177129276496447943445840838449,43204940484966876809023267388385050421,51628868204948562625388929649881741473569078271047827663011640,3169280050826692269940902641466,19489302076080480916637103404490689389359385875879470658741775877553477932961822981956,12750480553924838746745463324834948357374269284396319616744604785711660655427936801906904984895314,6302379015660493276110650991369193923289702000546467462996,188614860271745837684244309,29856974723799011426673701659525045,2831117511216525507577798787154909949760200981923580918583345806666006150161809334,6302292200999905462141124304152380112662742775242571923390,769322778442371264257844662100182381247196939735023551,769322778442371264257844662100182381247196939735023552,3090491791108113785326597793571373688467263394138709631306116687301625491435208661,2327190338855725425094417860376145163905218969505281789826026374606547341904330712,6302364048420798073638504055258536102260672065931668373466,15603719709787537213449439279076485036631511043062311336667370229453174452899973578739,64482876714658514470453622872034454917521393011695238072942591]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 12198932277202071659051564765814343357116173016799173132673509505128910607263391412252859961722452277373204063943840680750993154278557378803988793866007045818687276132361968149015002148638341982410201123496815920780000382033626347294624854236932147071905864275049475561271956899844750411301866676873695842507884896151605541229651573416974492939249874648161610334634042605592964231151265318109976111039021700511675890632399516182984632078557705083216683383781480453422135068302291013628733513199897632418083678539993822596038261797573012865824235251096319064137416204154474815807897663038553192660430549180180565211448599760937167197715179705360268588399118858477064751939245459322563996309081752417938745513533839070477821845638128438535506307485884834888923071884338451525593575018272555146457012890398089554507786584229635727366749766440559684712146691933452176716623436852719004553501749062241476930915892787415370019128025760105356057560891442720131762565204403103897159992493945599844806163342853968915609013776805673232565202209336587159482086583146626428851189402976326817733877341618672919902586616465022924652802640115302225635611936429871927389349598093554030598357058548370479626238980372204701812822205309313340173123774268417260949979694802290550026861392650156569788998012094127178388675622117520852039302659020356449014947181769589043471247478001310065010900417637878237582056304873950873601540717644926533534217487883698715628609516800299301259077225062747218831882122351830998275449927613024768917990036188352416385177421055424597064318920309811962698042540502462048238477179482489741726866706627676756948883678574511851780752247590004573590934328310815778174072218291020299348096730293570685052680359741733541285319503237476025862902840013578554100193533352525648271530005374269570911987854214795867959258343996503812096889725604079696601615145402532392380691728988950314728172681175325588716072443544132788180981811414234509436442239209720916856536936983034764698273083105838469047961972691921445370038013722619390389789327054757482937428909116248011680434140541925756805521440682630324150609856404298916940264749689064885591324809378395077614164824911563565017299891734949705627492909770963793155825673604924638544056102717073250559131498816097138561433988131859229003203907240634214899521582712314904248871930718950489034687371378258794839230777869961797808970614481104065039666931053478338722282000938181579276868273767195527175388764499641744375538121787677978552814775231739678045663643740962191189918628485527957401058663885736859412835528051623837408634960712016665115082826480810698422495490533233863435693374193842257556998309201660676337057749652117118527580917615544212042450328492380952806407537518817644744212305934756451622796738892230017564447357889850926424897864573540052734162470561586875016611754526016385964764101222607728556543490082281537488075067238139733943701805024945838839842470487317624614893783775100953213857172016052240010350866066182479820187085164309665830263731697898741539272854064673382746506964339173043691346621069)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [51628500406026428097115880602459266430085235807383428917542917,769331548879491952347557647284760551481887498349330521,3109849254287756101743765602394,1047160340257867406124060747120244091821879194865134215315520113795490230211205132895413747833,8578235628734474680338981420521851857798479514667910251777292979530242018789205205718688636846207,6302379014197564342077074652289445452477833750618168901782,769333375756538615976205401890801446835662068265009335,3644650234838872595242509942969,3644650234838872560057064112315,3464754695844938206433307763517965813114560851187697408019190225748157,769322778442371264257601233523702113555245933666255057,6302367043769831216152282606761733418755776950770270126291,6302367043770054261715893008138256683836459466743369613524,422939670205163315286600877885528620812957219486346951335860682965,422939670205172299868897934557420345253723334544001670020116955354,3464754698255345209962242245938737302885493902296130739026585298845916,1904750941136173976251151667265357101091962046496803527152036685135897402383417565,3464721778320722440668704260653900795336155068137792237216403929088225,2223440626899090113994898257784411536200881114880504624981473015893580406548152546,3464721778320845043306955985070373589244010027059947136278748307308807,3464769504380833110069877910278157220145878002267670875824365604618686,10304662541230402149902887970324927,3464769504380833110069877910278157222742105665748573732461709272465909,408123701216410080750531149233985756667286711719242289929186623995,114020457515693279722179209005070737881291834489149645804525525558708967365277308522604160512126697983]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 8849154360490484928456702330482147481071881197070919302880275913492575819586030848078918551899275305700876678751412837672944096137883683229906830357701804416288863882963093496833240183037952966924495608326791496303192657089179983684850476813963497911669519538465228735010850336265415965853615730607919593069333351260791671606111209973783692956826611723405808503670860248522994810151107055253188090721637769409405018830770736618799163364253210231866390092993881487099375192640466893248965634278889923914902304198659893316027025083278013459615429331981937005192795585434146105870474580542736337697407494238983376066472684693357282830069243781029538505632878452086859061030303053942631065696921890758510114131162190973293056607525118451139090628266606126150145308584881119211319508366639781791433928718967183745896733131985513211156013887878369950076116551765317647947265585526872982274732348552438265248948934570779012384450036698753205632491822749709326525577195162034296290446559499384445364779942180024857610821040513662236488255997349304901470450314366585259555861840759307068510732845528159348649856452336099638976825402611460570527135433472407979993569146525078251311358925797002989600071986952097316570210896615112630055761004447821199938956838927857460479513931220673040419704817394640467524315119812868366670181514415268318206757744907941641299503195726979268155663558596816751984154158204827698942260013461688510271024529845884683258182184124961921606719290930266295106037963892766652050577803518508393857015889239574077571907149999931399635889528880438276958660510013393997241738824339730359415855478212693840403752119645320360899493739519667436982535703885269149537981972541673949881337545960153068558488823223816821212574265162941035693901248036741685154125701205697618445173799092472304295735747605999168696682545262772651944626829886499576453951748573667499176790437010888176430163018027880688344382994962098382362645686998118147927966866669452381638602516944564880371623241623469938217187478612909848420230482521959357569474163242088935703574731582590639736827724806617195560556938766891058654251387923333743708210984178738306154860038116447966573646289558528713037349265132350855744255664110350918915457538055615785438088697066608675138145749580394777121914996737636156995289696317906749768329650455147926973599040778977218052166820393155579751610747778195777328907597867971653627471241172423523744814660314939662105140070417234010563985855663566363641107392482448602784765114949355027616936626713847589948841825614865184466583672176719234996305096798885255912392067638999213497803432179827443674920325879619622947502125828716611658482671044006701570871830364815784246377530928662449440473739248139030455002587644586248662486833089422895865155962066687490690496342219046489456169014491168307789)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [422945496140238416756576893344501613787338623323582201668583211673,369126600255858470284663621912418984723907348681856277319897231400202589880987,1904750941136173976251151667265361488094835188467826562124062315476303932289598109,18580588895314337353836856132780702,696981374102783342633197795423546388791967,3464730012272144030966191055267185448903309764969513032697830318719651,1901697160481371889523371295396,12750219768556830305599038125767448980404375398379139499605939482778642524030014986634598887867049,500954137036069310561805299013702625378987,28383337896203586468620555602625327272938633912976968189142741770516742831,19959792747151953893161249061421745,310726995665383608748130996,769324241371305297832966628821911344577726819027305145,22342597011537020489550063080137690877488687688764130670272555935693144863081618752186,308310325320554326405726907,28383351376176920043940452935954421264357983698262010709128201994402972356,6302292200999905396800263471687024095747189710151826719477,3464762926782958611970787719808579186269867442945356428025156672602871,6302367043769831216138324982500581069751812275799277880056,3464721778320697878827834971495749213347202698135594279219540295860985,769331914656488943823602119012243462175672911049179899,299841940706200689240064765,37488251950855257375487,6302352075799385086106382300025552522322568602740034290432,37193104045675904549635,34805882684018522259616772438016773,500954137036049498683407419134532070327052,297423793991242603572085518,422939670744652637717550320681809812780914566293149240843971248911,3464754694840503849059746784509335400616705045438623470902180505371412,1399409924938080167488070440100663796712214,7133802969120097047,93911471977828524280370597825284337913927923319577,769326068471533658623684319140626850862407395271164699,3464769505385954118247448451292720634282168087568420681202112067453727,51628377773450776432139885174578331128938350973914765499745056,17243091169444481678386475574358133859079478609421074185853367387670436733830652379938,23042055352555132662802367977931555,83083646369913287366921568327295615783,93911471977828523468945463076623685056813257737000,422944090069524520120087976734693646945629735268439451799565812525,85080734083962072817891212690069275438,51629113479075677190447659360952978072546667785780861303440240,307090181988676964978180977,51629113404235100944582472140106697739865549016691025150133118,256942080996103311753071480607362194591237364906736519296052436736254528603009,310731423460564987855553419,85080733776914257448889236381496034188,10385831768342660890769587916555152,11240621012571349270275177865137719068681323410,2545511825121595661113846449043,167496845590928366066910446216868709273,51628500406018754812062923646595225399365747643421451980555165,422944090192145122784696859813263469594777059927485438303174837160,217629966953473944232969130,25680714168521618998188,28383000808003157023357619335854467538078782970912082843552352823215801261,189495756791838498198414085978396708164446459426522464799272904395200061925225598592500667,769322778442371264257601233537007381120731159055844284,6302292208673190482438950096738823562386975334866403902397,3464741532411204035957743274405347012876195737773972322334676679574466,769322778442371264257601233523701227985414208852083651,92084595040049269817206781868190444967569830757325,10385851615280202795499763614630862,11240795292974764084876422234882564359558317012,15603905006079333268925871389148136357904304660698050688073619759527691691167444845533,6106132768480603735955067010852825608484957924173211419615,27585255720133382792742142189814752,3464769509403299219911072995606188474102526880573717289572177636934626,232516635032932095435104023016717413603421963459595052177753541517730974221291,6302292208307815073098247944042533918627553569623235806190,1904778991159015381356777172185197279333530157939989489538494130692999920126739455]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 385354507710155814066710501318127741778919054408802669391278992842871158033698702942622763750655761703974099022524716015250766713543664763789989377318883360542219581125500361235640620105216505158078449792086681707196679109963104983218922848018373424015802986129069985595082108591417554337302296507177438691950026127765033555074031832044778708299669807257599749326172238550073248852359769916190920899317520901138335550638664004770328504343798358742472916979009787676625946425459868223192138589101500835608440168650133602351683084388104417502832791130376726338260908887686507417894711670259689669571156158548768488398115999410184194492599507947948053370527848853004577516353509408203430890810091690121536600298279611906104988261374373525514554554950667747619832201837205404529753758442572383558468064600418777106502825191164039226561575241937898813673900304306601822765742848198530036568033506117801688881818767004798850721132674389067734385300317114432142917069630377410247608170377199647152583712585170742381656098142277960191483616784833458673923104300152247817154943218392122900535314958667245724325381072585234795156768355404003260184076033279211802312129463781289180813601091422899367898586849343939929826954652195834650504413440711734854130592939218066146229699814411170670214386716083165635301072776767826846420202498984051345814677698790999744097954819840315387126682861758571288538001827430773932208324668878951861269158593650304103274253598730083648885266655648906875584047860538227948472065594191216691231763305756487936615886177880984511705259640343527481124431586184433073981950878722658136431173887101068046658425179912838937941412709219366204161634260893152462443397687262384983627192496357273791565839332063078409571723076337990600079778622127935492671800742397478990661386471544468826168086832806324612477934158471475712188191706750948939481738709675542930241273927149729921707392843160448757037623989181353165024728415408488844326497711725846179831830108477399125633386601266197284928218310645391202090386083973760138113304474956365628419348108965038210988588719804124220172895312876386036725817339124381333971347622507479737551214365166160321937034768687303299128269994250093014620408787001129184215712748604060359873893180318409339926764087363867790857406387428734233108439576805608906146885791013757738295147467424576031395087607383398702152566196022276212574781497921886369088799943954718528539902542419245087342301887687775779467393113227043334327983379263985010482036828599341053452186138410614124001095900611316201775868028098471647210820051430105252679943677504283329423191370843616281294155617433989789988421361091045341102821427783852248696823244310099533615406712834276222998669593127656975009500537753243607731089000698321480966449979672471774515553865700201007968043381331798297903521844748565967935676781437173902869373048057446737524287697747376829178715943364926853798338995950579890833377852907034534831397013693964562096316236891886418245810110896284900684501601501178984794394313586533632553113987743153974494224548649428)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [345595399318423523874243016010120843476587033926129216779644844667335798604992,6302367041576552789743909739914848835742398149260377244869,1236237474771980884148270402580591660220813736856470734,6302367041576151354552264705758239536765541974309921539288,1383073048011961888322128712470796077581538,1904776274189779725804372279191504803674794136111862822089781263674408554982065425,19489302076080480916637103404490689389359564439755338807237780051122983257221670815013,6302367041576151343663228964288208700329528165303521297869,1383075040069103486720682183614463351375315,28558900489821015503961362915050965,28383270460127782537213720570427343440125817017883611030826235216686138840,23319495072013150635482,92082364671513486249340672037630854467035896628702,51628377779437087138647257544959938065190236691827783011583456,6302367041576151327328345150402967172071324459573272036850,1725645585262849663381185287995084768280853861844000850851069118072319]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 515153427865151747160719208165015391832793607611324285344842849434104515972217826111205556207126367431504578067503065676863511428184396023761831307630851433570519166615809675412288547384174875595551447227602926489994429118325545797745689605987001972194754799090648154388038927264446383274379520882576331781147187652438422624596714214922042542582253825925516914209603545163818095083131525922989021961846582151011932008217709637695363188407263916544076426444167316086767259901252063948390755301411631141508960818026927516800436842125182726759155098649671703238892102117752923540314238024676452898190540333793600354691433948965645969159546403415540035736606795376093163460131775565259984576324636666688026938790372489705383346784242460422328125562789660283811329276910875008149708792945150564839822586954228254622472879208800329548976392558331268433839089477742717215381730869320071383814269837496843047775491538600066685937821930746707892352066067980028438974092662690850039605467969480892129427119363222014218616142011633719456898175243196544378662198794158047896715277591550185734311696218484809600003036511739178197017300570921817731348961895046015791089525465069843625726995815789321342600288279468806011001929498876153462552910560606092033126979999812524495105935113480704972831450875825933732586235680319771635186803233860693708444342508580192232355999198586111868081818752500894589584301933907436844327842531069392834617095462855622134676338169723817058198963439325889774923537758913603929536050727593562148558844103041000139042625533244241060176595666478252708224479250757972668123704724906029470688497670059889104865982284410788948771102550445549220485460938999184704895778846114680304410202403936162540563134654509340468947769095567844781323210711567817967402390260438792341586387142347842562551880384111995474205650094918737284560537276360111707382265404870113247514480802366275246319972112342771840708691785549894647296561249878755450887987968256608605512171724946176961719930541652898029790789539067288270556103121979673304561518826291350502762826992051262569052131161583725924321913070663077757109191362342168525693863356184115224130041524837168931116727266149567652113951568220511553470484840520452103592403118307883055119159504512349363216250521803689073333591936778593999917844143021811073396894452758465640562228493920555939842876079345085570502310435451292103246462392565507511978210773241396554499604871485582341864661288280586965592004911729476720848166460800774792605429700559045483108482554922234840874190607564207407045385602496405589025996455535666317100000759014580303990918765372848059937726208741301223387737127812716940430612310556843142430919591771411281201835881770665029428835752584514041914884511851101081695363133484662390928012877737965518422703506963571061508751559068373957212376204263676678427911216577800643692074460905572)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [93912587189319004525666611647649389610717649749900,696973397761173752458366480077894745868173,1219699621752266726421557738264865064929169,1267801728500530117955602401170,85080734083962077393206224299293132693,253892851867369735040196538474715629464,11463955199437279749676030241762237229320259482,308312834077754950122194844,1238076657496366618994812569501,422939670401349690589746753834470151231373412423589682786363426720,163509891998116034056519691813174331302,28383418780982913611385576126075706781926209854366873070289702600429717419,51628377710591225545860092293458301507361481992450993735255980,2287990063768978781201242539949,769322778442371264257763532429126777435906163013011374,51629064379355262416946743248039034041938361893477120877184944,6302379014197564369308970630344389148851186900888666425265,310731423892980938812475314,310731423965091309408536499,299847992139194518105278389,3464754697853806972083438121285933022053603768164224214997994508306358,310731128745075759459649463,6302364048420798073638504055258536102260780167717767792568,1399409924938080157815483147394946203961274,769322778442371264257763532429126777435906163013011387,3464721778320697878828932435850133717142106030788823258192886629189564,93912720993790195709286606528929432848204622645186,6302385000508270849463404037311905777476711429412612392924,70273941117492704824743353685628244107026535159789574334469402416107729185919433370457888724557285364,1904778990717573234374907284041793907615205085003441075558218669313035099257489407]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 583360937973592618106408692734112452503353118429614931808115165763023811754383227488560851878851363258236186811017569986297280159306278076635756733039950849178312714691896494150862949434824417012729097158830075623516498902497658993951141263796730910524335246774277937368128398452706656319924603404817553072291156421382686622574936182050907935495530170874038853144997580140362885087980106114852504576814981686057217319316067049595857571108165824679511875556080627740417656777390846923847496167144147702320785056034489079383118495088917419366687472905057853580867869256089551501452404379175024812111237450567804273239981987916845163945859192939217004461884464727258817220879831831991862645687935784474068644010329202610081202526290965943653461021122755505367878715810763906933796997616220914795345349890451483805974889639366567211792659783214763801364800666047198458375778739752639075459595043077100078728742064454130313823718543128591514496040169414939091882836593362108486323927823686293027046536357712213889464581642625452731233392355674619339406325601214914729996570675484168132847659038150246804273575752038847342509396325692254789688620191551797680346384523207185459118307117513763928485594031210665400004454324558485216283450617837808271391523653595456485151900935785094916197781027180176040342328554108316557602560933295968827831072800956334327730060407442758533448049788209494508157935858337465363130791354604880276445742099873776139917024676574676710994286357169096400613388316635756732689108560895053015085526487645109340726997386867068697975392270994661861001463389004444327962625042501177568906562865750532446317508649636340459799322892507713605367500741194135702314316964587267497139884009380899751934244268935489867842268373385806142088099763408122085291321132783239843921144134349119405704959824085157338655656848562705602280243629879042383167792900377995410470403188968240132406643026653064483822441852762565556235913983535365179526689559748645825597195478576067975576326406755858179882144253121017929422589172337783492596142465741227288972067556503538011681691596604512822366854100824300307075134496070060840947754702420121867768846732217993238354595500886391534411139878684282201168911333842383407363189119195482469159573336180447864651260578886692663509163911432188432563601588976420009262367102182202462440174399405984915611844229369705522466629810390756223316311949944420336031681995122288531358409276630224314810961878935697926876459216476268072575926741032555368326738018751230953215307779540260499158038502186333107903013411288614145251812430126946702487189638193535546458588960657262474282511220449647118676186968917758298971314750115190152486350360316575630045888558487864654749908569885231825697127235833587128580644190747851203029452106888284533645802606383561299696465838617147586155264865568982675729532869911259974555961441464697086402402064321738725976684492702877024258696)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [93912854798261386893025455743239068738373658527818,1328616569487384284585354351132468401588303,28336793219106019395665,28383351376176317319544280991797447468140782124887300717263850173921413202,51628573965804716463925659793302705008481924506490728604944475,3464764572287148110297759615303187313009657635890060682499423370397792,422944693161725619875134694489654860333880869819350002553469716585,422945496140238414564235169024498439807543049414222618580326205546,422944090192145122784696859813264199791224889407010666828547934321,51628500406026427874075761510902249907854082297899354257016956,3464767858876275770899787264795675681429553518355304614166358568388806,170826244028939331033298435597351307469,379620269830417386161752275,422945295272982882189915437597128054482963343004368478560453052645,3464767858876275770899787264795675016815555625892055391876611950692601,6302292200999905396798267114605216711703344582609014802685,9367358125867207164518142637072200617679968248669205580048,769322778442371264257600966128653627913115353428183338,51628917244805870423035377910135517478067242948575683098888493,10385851542738455350479259406715185,4090307436956430621619302418740,3109858921414632362676747094325,33832327020620519869034866662000950,422945496802387249948188697911152906380935834537899520169092761916,769333010381129283250475870781469599609450069366884670,252571818975337411872152457243455768896,6302292200999905462141124547541296570722242563381667481921,212686865038479994162790933477553129808,93912810196770989831779169040597846020072830060910,769324241371305297832966628826747047856185335726131567,28337333719231024777585,696982703330798934585419044165379387541876,3464721778320722440668704260653900795336155065719793024034555903265141,22068054008985422447789486073203062,336095398351193232072329591,11463955199437279749668770045187862239736973689,423138205676141210732808570,15603934671473354266489475338955864379001466346100055395644491037422941839948961008019,6302367043404455670686670309556135037941377850094707460512,51629137999012370730971407757066901591708880956303942379555237,769334107622568771908721106023824301263746361390975399,51629137924163754798738863016388376131759367938793986328021459,51629138007983797104430452647525845405613511139687133926050291,11062029955984285082274325099627582629478418934,1532007229303715701835658893504081351980599240403751473566038920013599648927395230784072501759]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 135555227643428264118660585592280818736044671457184432412089974019822103996351959709432186077927414646145887399693539345299825060467593371703795294852618145373224470083206058997799394309435638221805691868258032680893582600457816422508659744442076164470508417496676259417274035853575691137394232944727158755722573032090533515111618346007241052307305361834018270871251708071691838519287028806688193525850894596906129671093597927050328995034273069936755455610041559399092483583804815030742588597698131765344691790725366496490442657581274266981908389856106782980648171865571929563220411997446638802799614628152872809113648585443325130178651891207242487629083144208472721142459385791263502352749997410716360357774122824037564902672555551965587045045111004949368300800148273891221823045379747789378484730443221482250343597473846793972938263648983547646119474876730716741673170179819823569497111372208186333439134844398839898339758929762837189403766383063029888572290356135713503956976871881876876719752043113663467487570295865208213641296399532795271731394075875008076003857170422516636197022813800140634713217258370874655667927273884322762937226335413332927597175212217648375442828652747789816014213981990771866734656487533688655542661365611302979856238625968360540222219647943091292057653381572365359185893671190753180017032081250547335018372283091637084666137323939159117805468844793487591336231825307440427735995992092120958546810290640153508194611173228614803099087748087485305761673947557859579889483521361186534494417368467892472568998644153762680931904376643937227489303089325092495020058082815634903208223205970399305773400738083045392669939162209578041587518648736307041841098639721509204512177063438552313141356730754139963064180462318958393521345568991279774889753783698849829349337447998462955377767613731593132052872748732273939357850824415907654819421687452662585113545572148348770670415630196264064365695079359474506569822430110615770202631752509766362469652101653397432522624291570286961693971569057765333117761893755401504669978835655878578689912521177813902836656259564657563410754788547496680513081082081413935014533642202942640467045426956139609522346695047603040399550617198493760848730643591523080572529389163312059207961902338891735175238014020498155810355983843381760304904113024936450701440099314767505998385402855192625806767062587260305388582180394881412743808004202117294772786655920045684207003128358498860204517930628175470402956722571101772301910583346589602685131123724007255781128095508884561996600794247264966766585941886246972645109784549200000229045579022326505179567014410455237024395171995766559205636645709522981322377506883170105911086369602463240639894804794073949834488133342100207931002850665372988650006083929439151903428445880256650852031787976880267050018791654643031691842008816322631284828726907034878325864924504329249259257010486457907438480284095101900883312359581081692683304687899922328019206185670996115692131850808799175384)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [1350345453611362925082315075638132645218881,769322778442371264257600956225133313630073154235190067,232516304045686608881411680203877617879675359895044351531499246946409138506554,23041728536384761556603573106821948,30993978218240397690968363106192190,769322778442371264257763532427917851616291534912539558,15578703138663398518964477161917351,51628377710591225545892764052980696803526089575057237229358028,296213834991799473751575502,2476177507677936498795610753999,769333010381129283250475850935744378806158579679546321,295011698492808666714131414,51628868204958794251931062039806204467508055704117709202967515,11463802731668520931271384090975318926016564191,93911471977828523468945424390997547476067257076705,187009140609789564987637174737662726572568740568040221504045021064200294007204020018629611,31365000121594642547982358472578441901080598690984240002226234877467479026,5575665473702500919463666415551081361351429110,6302382007352917639333694727998460319113303474076084784119,769331548879491952347557647246074925254219364758932472,769324241371305297832966628813446944640435015079906297,93911471977828523468945415926007962892250945375226,769322779334450082165313469731754628630613248181226491,93911471977828524361500236237086141717598522264572,93911471977828523468945415921285596409381300161533,93911471977828523874722405753874242913469338143742,93911471977828523468945415920547600530246162336767]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1806324290372118944235692043469652420887917889178025322836678508589587568828229565343072790555398106665693040819157238605024153941990945830471414675859727523791128677847594580221438773889450850808593307481363278409428541234467769892965750608691398576254705756668165779719256229345768833989563914412621289919461283415329491240136982025942631129955701412755494944291391245710259351655667801534958372373181662588250936899125888653385026861561389309429826641330168942108671343581465104189346024615710461029213582381319016589459730538803918829990042806132085978379181718078793802765865175248937222845286207747563947265871651123157291951690143928684794374503178973452581744734104851277998015773646336216659101916135793403818415086369038315329774827545287764979594736391560646787629627102747842959673831117165931752734671925890026832626252394974895427533477386833706693025819712787118759237502545074609310929969383169360758985633098664854873541843933524232624563083954676871571989254172462125434282238665023927387674925667785458716012670763515674904925910157278597091385626050879224236409714208858992541769028179117811151922802512010233219873229914915065919725120706373481451106441625649978624684356864407090172595455755935178450308294483930525033017617200766491205621366473798498436611351412153306580841268152357896892179580215351609183437772181698181090577224074897889058463166993969655568590970626782939363613605743357849507961795099902567499237363393269518373148921967007206989210248380072671201847776105972327236681726672772129526260714885921620695391611193092635660520115261973061621027194569267014445986212073764766099520798058936591419700228897664190087888939053499545844033521463250081468310505831808234921726324992823957168575807072569619348884487153578061936214870667073665079889790068372836766351044335813311087647413049480452941971401329207763896706701661654894750255681241948400459011220415563361184941758283224339094541685317023355508513294988831177082841476744254327679378033104313547272034714990571163710616893210647165314039622771245009593518900534301833572978476597105227544545248934234098425199145376441600228025561583683465004048138089779350484622169748402769078554119128369918285040193472631050201867407415580043504559340593426620942227818601538827938379521055487368240169530977205700947550876922822093348628014726083014402992057186508591487177115335648436499215163765804024006076810080074331976514060427037905684863152801323025009446094966118930848706703166358536621833916558239461691534591089152467432301443497605144330031356380024103243033131732358154334875155250544517634996745758197382774210872229438434390231173001261969688835591976931634152991299621790905824299756220046075505409765832931607224390294462536520178051609929498498439266648350250733332020929603464797588689113537102660617782098631648677460640803185283326981752841724174550660)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [769322778442371271569409935254210558520398819047296007,11463802731668520931267750966863720767852432392,93911471977828523468945415921433170361970976672777,51628377710591225010571396224556808333730691156926420468157451,769322778442371267581725947899462939881050627286420494,422944491803960752694777666610764322405995345389524798876771863567,28383337896201978623219199243637404524995977795915225515614268117765475344,9367382077321192194238564587589944267683725036555158309905,11463802731668520931267750966863720767852334204,28383000808003157023357622259616103666862853516320225871267141450808609917,93911471977828523468945415921433170370768949136510,10421496534985798134933612197788371383132596281660163640475,769322778442371271569896841882453178191377287666388285,422939670205163315286600959567255198188627953209769848274202283329,3464721778320722440669800342280405917007569934116642214029755715865950,6302292209038565891767688142302390017633807684242740006381,232514205618198279101987553352112377367096765036211076683076867263653165321714,15603897595385622080682783467898115225842861230162653202142538474839517259977393688063]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 18650828297997109947005738772040518760856366833515286466504330847870000555048534737931183377149171520056296984920591648072807336239964887125362576620324535436206787947012832096655440820913211060554758145161251995970604985026822775018260549965611582079360447322369366200961443674322961032162818145857992387358410829839698706088778793611382105509592602918889849253593544854197811759124688242652885734622475738801978176244964554147891200628002598072829945882989397213554644724247924048386498942682533978520333371954177174515571617505132695285647752343351132608220779316087414297486777554905290519292218770068008885262722019864564414172511676167447432898129792912343432937621871449835491280243444583233170929600371847321421960637391078100979195513444948432284875025860233687460117265370800595409537302537048684972955801897188282235390300883087343291776299063731950639367197346058691469370992393590808821787957045376853667052458690645872909107161923070102067428402425721332039013143726539207513212217967022218417111166289668355034131448474968641574641172019336778593549297235075544656603145547807582519264145724619141056782538132180864470293598494684058444662503633672883730385886855158031809095062377401478393119238627603367206228689118362991266563914517671850191629617575507246678479238435080844353146501730626567133209440182761269505237574657848791903130012268763361339470771157672209187305583832985819127081211439354377227451682964354521823100839705440257265496811911986587069205487784751679285158061109598375478596721574756453139144960847722534855083409189351078815980457472673077352907155160725557105275011513183654448152957750659587516251774871294103623676839847824459580133666649604290083401633260828234903134570472436007812997697589647529901845721954752780483664401321214795900480030702947539297222997071028699506458643092791648391516910683883844339547286914765957475109726223492772755129030438787814636333415148555175796167294999041839931862613496995074672173020555192946589252848259070940665510877432208453597623740131841288282111529875110978876347530048393048628087573165960121905103627875768428827923453710561701051781948429332708423749841599545130171772953822852764623614106679023248925058147308410128678368321616046081991198585227461700214890590987367257621976025584995893484782117316039532154966476144161694558257436524098165213732948846291474631759899610348681121501168003014664191093054354781025703547178715100825140694851286745210658670469712074409091141067034706496924661707321852869097916433786748277885541405164896924322144440320416873264539357566507842392853238044891494698127684475978598357349453042420600922335452816271353616809940592967724176849564819883783551179851067603751058905799164643544650766903899129396119835966111881932909052303847983625672941082942405455158980759874822890796308405724761999640371027543627835498450089127165400447871929120004529436131674)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [31436639010990706183767,6302292200999905462145112799436120215274090768943713537624,302267762167716857762139737,6302292211231755028068359528003125792477226582903558164058,34156845569443243731684073558134363,3464754694839817201255835377605776631029791062109657564398859704520284,31365000121594642547982358472578441904405696921406894851528149452320034399,93912497986338210403055187540542028943011746336353,769322778442414829706704715683152218822913938666475106,310730538016849450333949541,422945496262933849767143236739972832060942128508629199304131006058,51628500406018754722854497004806094563989340883431514348899969,93911471977828523468945415921138022456792161111803,93911471977828523468945415920547600530245893869308,769322778442371264257600985935698684274244791479750397,93911471977828523468945432853478266764072970538750,769322778442371264257600847267066157832934374335500032,769322778442371264257600847221125943543783159042461443,769322778442371264257600847267071471197819935982538500,769322778442371264257600847259812602915246598213455622,76737593905567785562525488176648567829564315607589900468539144,10127499856820235947296214756256495644400625678211334393613,82964478827071372880250591283253212318929925555900654386007822,9367382068550755073550474630928635103025003909616286224143,63078620529366368220418810391667417350300915940195346441752337,51628377710591225010571406197012447557484551277504980537233170,7700026920088667995656593065250375674403052547346556342036,7700026920088667995656593065389089032019154777855876517653,939944692393636229938548958160446101616714500512075542,63078620529366368220418810391018380245402061825927065960894231,628634369274411299328208799143105067699404951320361782462893182744,51628377710591225010571406197012447557484551223446387550899996,4745373553088717767176681256275012947864538863863586510387611224166173,3828735366405596014158002743234673083628002769895537109646756649946912,11463802731668520931267750966971822553951555401,209388686248229964436971327686788586462415768543502340756215500422303954346046138882903952,769322778442371267581725947899462792307098037610008466,51629064364377793236139004672758014113780411169279571147935644,276870726784103423131930527,769322778442371264257600985950208449864290808405872544,467374922656933107197021819242512668091281909562430592571033571233,51629064436225214128750494740943876812997507109009753121640358,297423793973223812922396604,3464757989867331448948370061382007281463313012591784391854221939888061,6302376021043147768696203918309857901823057855853624217570,769322778442371272234024022330342218141513227383001062,51629088884314120375381036232346790336688659104782922525626346,6302331123712848963358556701111796857608694025605903994860,3464721778320697878827835060774954586887931749823907526392814077136893,127827007832846935474280490361876600991525604019240921010168234865127234204954858976890879]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 606232776144825992420926853340074810560497350373019636669459931107349687454936725811000015329535022069746187851895481153683806800052644480961135519924819342032449505088441627157009846039452380510479763821270374012478305939785234627936552279671187509744135393630721402430462479438303086937229228181656811025106417936903116949186517958811799302322257092244995002616391130273629068276342906123507751566246235651171079656117640450474244364452203398964561263659889848175215496630458422321375608966319121365080746785483562595093692753098120732785407037167723711975006187268487690447940082249720088291407317512736463088664962755486725328096224364452049670698977603540708926492680939884604441615555348471955218396486340766514553869859287340639369696866976187447122523401721467955737056798161132945140280180282429341550419774228272606596565833801295494573814007559381858798447221408168352271325578047875603822069536407762108122350468417693178588980993275162049741679682487617440244832112756294480784292575226475953552617008727156631511804119514560929017709504380504251270622699837932888725501020663135942265131362831355308843358490356741266782678355179094702653165591999208195357110769714132741980351664620997430837634326875884298085518463893825174296118454397023480446844270591262606838372777753751554406301313149397081594731497677732403600880964277369331564517606192612311190031304554105050675670861230721532127709195835899218909441948498666631256644806462570493997230267467614894008654340884998499491380118817539369827755716894491394684164020515904379423445728879976076550073163395367882955987941186667211729536261982132787606936799611234223897032268694012222177643981105504985499126121538584487512119279010233286181700863895049716530006232610104443041275633963350803660442742683604403143173710274875460837652190863886498727270976954625385321852123836480956791767864748822462834653200778842504119576699762507170489947041884820026486219526512952772911804804218079593313248968685887976723616424844243459670363331708905169959919520110072401370307565464476666977476345265777108976673179025777444456583150896583252621412145706040286420811430768272772043899150772030044141415047755699877723224416745027609133621226221912495784394971840416805573545913192523243881917701186471600946441047880638756939370313492215442106194687520293824749054775469649859942606787706691057410967915198092033117154753144812718515215413705853091680267812708617633010489425464440747304995138636558082309671262849016623262765643660990295595525774924984576543754535282894979645450796123869642950707930254170032405436560078065488377400053024243646417025485430860916894220205689554494642455795254604853620301062102738152904167661676811454789701191373972906489115423232356505060166635210886557993417302768007100635466233074984449887490024766060302310398889853338594297321619712645834066097927059216124371507820245596602606641629375827276159171760932501343013072357226790804727693301793162576542830838104864498681154404615143483193039556127898112382006048191696195530296220580448116718872947442431926062284185846025755329875335520142503770873228227003128631591246998784162605469661449464735414217)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1399389981893129996492645381697231539065343]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1186245941155246038160773241605382544842035875163930076674764722011779340630188955727533199888453771308029664819823505112933764936744852159800182544975098559104202433043382071467900950003554758357232732753002344004987766470918484806850947168034926368021789296024440882106740947403803809788167644177635707175861753267490155254095687178506814538499858228591074967031352688049665058923595569393801174040056810067319229216233890109289703273889037199290936117669010830643389763335779931055553786907823931320858332157216341692405433356769133279461562852161679492320012252061586756289908721084701457619448242039313994801062416597394006777882656374055882743734351162573173679267349772766014860638034424956253651897940218124964043123280583343610370363555981475318982547445095420350212812030346142090716727918147577019909790232151137505045338181970100870919073855896415383080544797370597461247292976945226713057857408639271282018723600089079388515210562002826700966869166637013611877609258960367570331554313769283570587425121459119225030047432526368332303175537223777587612935838091135446047386731170546634629926320496054483652715768643609150101933705391006269200298773301915204623872574567666173056943137282424825499703508547065283578824285803671533508865308161359692470141528377743623539159268209409686228007489397987000957800783903465038138151288918254587232030063226032629273969799052573055172253461227308573330790411705972741750561674586342323463741461617251904170230840926066879144592368913076931162825556113605589369887112510954206414733428222262053152479365465925872010873245574840685577118788205142443849394382132651798837442900203761558101081608500428481684916490706364316759935527695450150779922029035441773853688035903229974164581033275212040200032157450768982169519427572938405661727124629074175465692103707464349408894467595772463569073957669952826338088502315156847503451667631943534695198385447751137015933777427604347460029840604085368101998581147637834926455221896269520019177529959812199601244257678505871134550694886419993334723382100424623059424534366702441980683144670286452750281962650778972952397945985646219344483001320092850957257124773664841401295826149936519035220716903070043374423209574125953628836290943798562406909916588217286154511863989880101082492026257376489717757064418164904107598609715464247664819090797719985281610616262311417769257192462055436290707086504414219471890921402940670000404872200269525146228974496625142849505540911747645931690209954600472391443429541521699949779977834370162550523917641198302910905294741692031978118569633095052990070563500115812324498724130964879066457781288306093337110220258218905413010731796233304414824250321971501423749381149265990796000980227401829198550701615700608384975143301733466750688317639126000880236042290593247328287076)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581972260136620834017742141611223113464557667466291970048 := by
  have h := step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))) 20991
  rw [show get s33 20991 = 231584178501592337520581972260136620834017742141611223113464557667466291970048 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have bit9 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520581972260136620834017742141611223113464557667466291970048 : Nat).testBit i → i=45 ∨ i=52 ∨ i=59 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581972260136620834017742141611223113464557667466291970048 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581972260136620834017742141611223113464557667466291970048 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581972260136620834017742141611223113464557667466291970048 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=59 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
