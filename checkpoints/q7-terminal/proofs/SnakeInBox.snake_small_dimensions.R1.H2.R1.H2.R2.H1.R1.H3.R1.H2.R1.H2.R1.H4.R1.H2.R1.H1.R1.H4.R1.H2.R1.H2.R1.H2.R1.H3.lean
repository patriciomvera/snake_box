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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541129293829) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (leaf 79791760605864921497911300))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 7379454313395251101828)))))) (.fork (.fork (.fork (.fork (leaf 7379454317793297612932) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 112709673787525) (leaf 7527046286980775231620)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))) (.fork (.fork (.fork (leaf 1187857) (leaf 44531361882121)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (.fork (leaf 98416291111043) (leaf 116008477155459))))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 15944596496403) (leaf 46730922074131)))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46731190509573)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892))))) (.fork (.fork (.fork (leaf 1237015) (leaf 47832447000599)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 31338296188951)) (.fork (leaf 48932092846103) (.fork (leaf 31338296188949) (leaf 31337759285257))))) (.fork (.fork (.fork (leaf 48929945329673) (leaf 48932092846089)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 84122774184073)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307817394327)) (.fork (leaf 119309428072601) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (leaf 32437673631771) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723)))))) (.fork (.fork (.fork (.fork (leaf 6862900449933387776138) (leaf 8043618171440365453450)) (.fork (leaf 18143888236557) (leaf 51129237069837))) (.fork (.fork (leaf 18143888187405) (leaf 51129237020685)) (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (.fork (leaf 18144022454287) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882915343) (leaf 86440483642843358226989070)) (.fork (leaf 86441664234464075638292494) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606218043535)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945))))) (.fork (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 53328528793629) (.fork (leaf 53328528793625) (leaf 53328528793617)))) (.fork (.fork (leaf 18143888220177) (leaf 53328528777241)) (.fork (leaf 53328528777233) (.fork (leaf 53328528744465) (leaf 87046201075363972919787536)))))) (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 106113677910161) (leaf 106113677861009))) (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 24741763391523)))) (.fork (.fork (leaf 55528088969251) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 88255274414891845003001860) (leaf 99517413499043)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229436579) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906)) (.fork (leaf 8412490009117514285188) (.fork (leaf 8412526040113757855876) (leaf 1368103))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 31338833174565)) (.fork (leaf 57727112241189) (.fork (leaf 31338833158153) (leaf 57728185999397)))))) (.fork (.fork (.fork (.fork (leaf 57727112224777) (leaf 31339370061833)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 1400875))))) (.fork (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 58827831894059)))) (.fork (.fork (leaf 102816082665643) (leaf 102816082649251)) (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964941)) (.fork (leaf 33538393350181) (leaf 59926672416805))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 95119232770189) (leaf 1433647)) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (.fork (leaf 97318524477583) (leaf 131403519221927)))))) (.fork (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 131403384938639) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695688745)))) (.fork (.fork (leaf 62125695688721) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 62126769446957) (leaf 62125695672337)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695639569) (leaf 106114751783085)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 132504104607889) (leaf 8855234388183685070992)) (.fork (leaf 1466419) (.fork (leaf 63225878470707) (leaf 63225878437923))))) (.fork (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699))) (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883)))))) (.fork (.fork (.fork (.fork (leaf 103915996995749) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 134702859460757) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 66524279136281) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 94298575369917379513745432))))) (.fork (.fork (.fork (leaf 94300641436780481776877608) (leaf 106115288719541)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 1531963)) (.fork (leaf 34638576050203) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (.fork (leaf 94905178115550791936065562) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 33539064438813)))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723570745373) (.fork (leaf 106115557187765) (leaf 139101174472891)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 139101174472885)) (.fork (leaf 9298010295745849426076) (leaf 1564735))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 96114251527134608588390430))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 105015911309471)))))) (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 1581121) (leaf 96718788228420168508112928)) (.fork (leaf 141300197744829) (.fork (leaf 141300197744817) (leaf 141300197744801))))) (.fork (.fork (.fork (leaf 141300197728441) (leaf 106115557105825)) (.fork (leaf 141300197728433) (.fork (leaf 141300197728417) (leaf 141300197695649)))) (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55531042054213) (.fork (leaf 46734412128261) (leaf 55531042021381)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839052807)))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))))) (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57729796874311) (.fork (leaf 57730333745223) (leaf 57729259986953)))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 7181279307))))) (.fork (.fork (.fork (leaf 7181393995) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (.fork (leaf 15772278987) (leaf 15772377291)))))) (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 44535388921869)) (.fork (leaf 42336231399437) (.fork (leaf 51132458688525) (leaf 130306155323595))))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255))) (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62127843418129) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 114912724066449) (.fork (leaf 132505178546321) (leaf 8855446076609906966728)))) (.fork (.fork (leaf 8855446076609906966672) (leaf 1728595)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515)))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (.fork (leaf 48933972254741) (leaf 102762974726248130400632900))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 119311307530437)))) (.fork (.fork (leaf 119311307530389) (leaf 117112149942421)) (.fork (leaf 119311307415701) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (.fork (leaf 52232775721031) (leaf 48934106488855)) (.fork (leaf 65427317907527) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753)))))) (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043033)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187708924056) (leaf 1794139))))) (.fork (.fork (.fork (leaf 50033349713947) (leaf 104576584825608357357961242)) (.fork (leaf 122610245066955) (.fork (leaf 122610245001371) (leaf 9224371956933029675162)))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 53332555816989) (.fork (leaf 68725718605909) (leaf 51133398294557)))))) (.fork (.fork (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 139103053766869))))) (.fork (.fork (.fork (leaf 139103053717709) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (.fork (leaf 69825498701911) (leaf 53332690001951)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699612319)) (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690018385)) (.fork (leaf 53332689952801) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 1859683)))))) (.fork (.fork (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 63229100089443))) (.fork (.fork (leaf 63229100056611) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 8634112179769926238370))))) (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076773038304034852) (leaf 128108474425509)))) (.fork (.fork (leaf 130307497681061) (leaf 125909316706469)) (.fork (leaf 130307766132901) (.fork (leaf 128108474179749) (leaf 130307497435301)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (.fork (leaf 65427989127239) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808136231) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 127008828350631) (.fork (leaf 135805726941383) (leaf 131407143297191)))))) (.fork (.fork (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 132506789388489)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 9150666052579048063144)) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904))) (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (.fork (leaf 59930564976683) (leaf 61030076801099))))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 138004616011979) (leaf 130307900137643)) (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 62129722712165) (leaf 62129722712109)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 132507057873125) (.fork (leaf 139104127639781) (leaf 132507057823949)))) (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324327) (.fork (leaf 69826438291503) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203773485231)) (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)))) (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856913489) (.fork (leaf 62129856913457) (leaf 62129856716849)))))) (.fork (.fork (.fork (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 141303419363565) (.fork (leaf 141303419347177) (leaf 8892402629997261095088))))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330451) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))) (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (.fork (leaf 139104664576181) (leaf 134706483732693)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 70926621024313)))))) (.fork (.fork (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956299993) (leaf 141303956185305))))) (.fork (.fork (.fork (leaf 141303956185273) (leaf 9187586568371679461560)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459)))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018534075))))) (.fork (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)))))) (.fork (.fork (.fork (.fork (leaf 141304224768221) (leaf 141304224768189)) (.fork (leaf 141304224653501) (leaf 141304224522429))) (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 69826438225983) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 115457101795695841518534718) (leaf 141304358985967)))) (.fork (.fork (leaf 141304358953199) (leaf 141304358887647)) (.fork (leaf 141304358887615) (.fork (leaf 9408965512754617893054) (leaf 2105473)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889525345))))) (.fork (.fork (.fork (leaf 70926621089889) (leaf 141304359002305)) (.fork (leaf 141304358969537) (.fork (leaf 141304358904001) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 9482770506747171700960) (.fork (leaf 3187075) (leaf 3195139)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3293443))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (.fork (leaf 3178761) (leaf 3293449)))) (.fork (.fork (leaf 3326217) (leaf 3178765)) (.fork (leaf 3195149) (.fork (leaf 3326221) (leaf 3211535)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3375377) (leaf 3408145))) (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (.fork (leaf 3522833) (leaf 3358995))))) (.fork (.fork (.fork (leaf 3211543) (leaf 3326231)) (.fork (leaf 3408153) (leaf 3424537))) (.fork (.fork (leaf 3473689) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3244315) (leaf 3326235)))))) (.fork (.fork (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3473693))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (.fork (leaf 3408159) (leaf 3490079))))) (.fork (.fork (.fork (leaf 3522847) (leaf 3178785)) (.fork (leaf 3195173) (.fork (leaf 3309861) (leaf 3326245)))) (.fork (.fork (leaf 3211559) (leaf 3309863)) (.fork (leaf 3408169) (.fork (leaf 3424553) (leaf 3457321)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506473) (leaf 3522857)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (.fork (leaf 3408175) (leaf 3457327))))) (.fork (.fork (.fork (leaf 3522863) (leaf 3424567)) (.fork (leaf 3178809) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (.fork (leaf 3506491) (leaf 3522875)))))) (.fork (.fork (.fork (.fork (leaf 3211583) (leaf 3244351)) (.fork (leaf 3326271) (leaf 3350935))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3227973))))) (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743)))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3244369) (leaf 3293521))) (.fork (.fork (leaf 3342673) (leaf 3391829)) (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3359063))))) (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3490139) (leaf 3162463))) (.fork (.fork (leaf 3211615) (leaf 3277151)) (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3408225)))))) (.fork (.fork (.fork (.fork (leaf 3440993) (leaf 3473761)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3539297) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301))))) (.fork (.fork (.fork (leaf 3408231) (leaf 3359083)) (.fork (leaf 3457387) (.fork (leaf 3539307) (leaf 3244399)))) (.fork (.fork (leaf 3285391) (leaf 3309935)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))))) (.fork (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327))))) (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (.fork (leaf 1138695) (leaf 1105931)))) (.fork (.fork (leaf 1138823) (leaf 9664782352)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10469212167)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10470088732) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11274616839))) (.fork (.fork (leaf 11275395112) (leaf 11677319175)) (.fork (leaf 11678048302) (.fork (leaf 12080021511) (leaf 12080701492))))) (.fork (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (.fork (leaf 16643981319) (leaf 16644104312)))))) (.fork (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10469212171) (leaf 10470121500))))) (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301959780) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 85771570872336)) (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (leaf 9664323600)) (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 123154966773776)))))) (.fork (.fork (.fork (.fork (leaf 125353990062096) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 85772107743256) (leaf 86871619387416)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 139648178307096) (.fork (leaf 86871887822876) (leaf 92369446043676)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95667980976156) (leaf 98966515908636)) (.fork (leaf 10469629980) (leaf 13892812828))) (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (.fork (leaf 136349911810076) (leaf 138548935098396))))) (.fork (.fork (.fork (leaf 139648446742556) (leaf 92369580261406)) (.fork (leaf 95668115193886) (leaf 98966650126366))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))))) (.fork (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 11274936360)) (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536))))) (.fork (.fork (.fork (leaf 125355600674856) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 139649252048936) (leaf 98967723868206)))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16643981391) (leaf 16644694136)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [10, 27, 43] (by decide)),⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [9, 3, 43] (by decide)),(m.upC 11 0 [3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),⟨(m.upC 19 0 [17, 27, 3] (by decide)),(m.upC 19 0 [17, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 0 [17, 3, 51] (by decide)),(m.upC 19 0 [23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩,⟨(m.upC 25 1 [29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 27 0 [26, 25, 31, 19, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.upC 31 1 [30, 29, 63] (by decide)),⟨(m.upC 31 1 [30, 23, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 1 [29, 23, 63] (by decide)),⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.upC 31 1 [27, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 0 [46, 34, 58] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [40, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 17] (by decide)),⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 58, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 39] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [60, 63, 45] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 60, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 1 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 3 0 (by decide)),(m.bitC 3 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 1 (by decide)),⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩,⟨(m.bitC 17 1 (by decide)),⟨(m.bitC 17 4 (by decide)),(m.bitC 17 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 5 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 27 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 30 1 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.bitC 30 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 39 4 (by decide))⟩⟩,⟨⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 44 4 (by decide)),(m.bitC 46 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 50 1 (by decide)),(m.bitC 52 0 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 52 5 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 13 0 22 0 (by decide)),(m.pairC 13 0 25 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46181904453645,81366276542478,151735020720143,46182978195472,81367350284305,151736094461970,81369497767955,151742536912916,310099059052565,327691245096982,362875617185815,327692318838809,362876690927642,362878838411291,433247582588956,433251877556253,59379265671200,332092513292321,340888606314530,464033908625444,464034445496357,94567933251622,367281180872743,376077273894952,376077810765865,499223113076778,499224186818603,19596021804,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,178140481753146,160547220000827,195734815412284,230919187501117,230921334984766,230917037920319,477242008440896,512426380529729,442056560644162,477244156055619,512428528144452,459649820430405,512430675628102,477242006474823,512426378563656,24430153801,28725121098,28725579851,398961164933269543421546573,55572861006,58794086479,63089053776,55033827409,58794152018,63089119315,63089512532,63086891093,34536232497912903700567,178141555495000,178141553659993,169343313154138,204529832726619,521224621297756,486039175204957,521223547293790,450852653797471,521227842523232,486039173369953,521223545458786,21745864804,25503961190,29798928488,21206896746,56109797484,59867893870,64162861168,55570829426,32174977212080062009459,208931102888052,195736424386677,261709271634038,477245766996088,490440443531385,543217001664634,477245765030011,472846644777084,490439904563325,543216462696574,200133397287039,490440980271232,490440978436225,34536448719079703908482,244119770468483,261711956512900,244119233466501,244119231500422,525629111111815,543221297156232,512434432610441,525628574109834,508035312357515,543222907768972,525628572143757,543220758188174,239722258862223,244120307208336,244120305373329,525630184984722,521231601340563,552018464051348,521231599505557,552019000922262,525629646016663,31947657368,33021399193,31410196634,31409672347,31408623772,33021464733,31947067550,31946543263,31945494688,33020809377,33020285090,33019236515,26577834148,26576785573,22281818278,66311590055,67385331880,65774129321,65773605034,65772556459,67385397420,66311000237,66310475950,66309427375,67384742064,67384217777,67383169202,60941766835,60940718260,56645750965,302267762492004626020765878,274910391472311,266113224183992,266113223659705,274909317206202,274909316681915,257312835670204,547622564827325,547622564303038,547622563254463,556418657849536,556418657325249,556418656276674,538822176313539,538822175264964,538817880297669,279308438048966,266113761120455,266113760596168,266113759547593,279307900653770,279307900129483,547623101763788,547623101239501,547623100190926,560817239724241,543220758712530,543216463745235,279309511921876,274910928015573,274910926442710,279308974526679,279308974002392,279308972953817,270508584964314,270504289997019,560818852565212,556420268658909,556420268134622,556420267086047,560818315170016,560818314645729,560818313597154,552013630640355,30507002302834934255472677865918694,379611858025047785011482856,3723878398533908715133967536362,33649887875507965694188,275657520292919820109484269,33946116849130403926256,295012731564574974149791986,218841106616742743149580533,295005647204103767823323384,251482546378130106297258239,311907879299243541086212353,23909610725211147211010,2416152836,4026765574,6174249223,10469216520,36780085514,38390698252,40538181902,44833149200,3490025746,4026896660,7248122134,11543089432,37853958426,38390829340,41612054814,45907022112,129757137703201,129756063437090,129756062912803,402469848453412,411265941475621,398071264547110,398071264022823,411266478346536,402469311058217,402469310533930,411265404080427,391704363136410020340699436,391706724319651455163306285,31289353326164871090478,394124871286943072905269552,33945864629959086248241,191337842970930,200133935993139,186939257491764,472847183614261,481643276636470,468448598135095,472846644646200,481642737668409,226526510551354,235322603573563,222127925072188,235323140444477,235322064605502,508035851194687,516831944216896,503637265715521,110874169667,26714110299565811962181,37635807919851809476935,379619974628471217820340553,305892768649057683332469067,257527913381994995692802381,276870726549865660946780495,116241502544,2416740668871139603660973150545,111947911506,102821106003,110876397908,20203726429766389912307142815322458,295012141304800008190693723,114094936412,4209126706414113260082641113437,28558900489821163078034899138744670,461828554846805744978694496,461828554846755158853521762,473913975381508598435877219,2476177510334555939557612818788,494455678061052546466845030,24339961177120203982164849943744871,23041778044314926414897535674814825,3644784427818549221701916823914,22068380863841420033864592079065451,158197117715687752731464747466059223406,2060145022143449308805405741423,116241895792,102822875505,1911606725867492890238977347955,116243075447,301056917940763964056211833,20852783344124462227777016631529850,5709682305685905030576451060872606052309700987,291385511383846930658562429,461828554846805749273661823,295010370147117758516138369,278084965896596592349352323,19797493857452180194914308276294021,33650536567599694778758,31288614639056880046472,3268312835528038054057002471818,102823137676,85080896402689045516132031130746425745,110339461522,102286266771,113023685012,102284235157,2436495720376259463441191375254,297423793991242605182685591,28042366043830084112793,229723062631056051436032410,30550979072081988686237,30551231273664879989152,113021522337,83086161844304760700203810415336296868,478750269027835068952154533,102285480359,696981374102783342633197795423551758406057,3819501137640591787,101211738541,308304126367774272855937455,2198811231504886504404969623984,113022505393,27747218134252147839411,3783299521305122794240196153780,470287788290532664729211323,105505984956,8600633083084023788327799076557246,67797605706495997883648211980384342466,301058836672367999631790531,84567036357,3119739471842978618173023195590,664302963572076130396118206641637491347911,299846663739403247293075912,102283776457,680645826161727554313344698854611398824395,28485214002356463538637,24015571433298488652639064568369614,233350725533615477018628560,24015492190628864552925920927945169,696981374102704108421036125896660724355539,105505788372,3723877189608053071708579172822,102823268823,3763492480381354750471275680220,10304702164991478401066422056653279,111948763616,302259497323744320362975713,301056475002715806500065763,10304702166201142054406405964435943,111412810216,102286004713,3773395998924588214412358717930,37192671763905632932332,19797543375053751772243895710323184,111950074353,4129922732009881355041239863794,3793203041324257920268678074867,252690291461982438752915956,2416724951802412891149093212661,3525797111177821447951515521526,37634727005355653272055,114095002106,37339687195366940021244,102820712958,115707777535]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 7432131712696200472950178353058925954339078480254220475925486705066790734775705675650657754101461539417166406767510468953002752796957678980490648946410451204830374343048067310432175351016805269465571049360245955010003962738417529535606374181199888004217679092908415439175242272482083255012897320944895192014704688359437612208725956655049843130435882338732079454933594208549821808863120043811230595598634672382660048009212305776698205210474004435610572233903518800196083352698203639233346812014658216732588231188790644165160820180679580258456931967464471082753903904594993970007289572987863833946124725889720519200188708459247086624097032586578386620143643820551699175559661338160525735607152309003380151240086149583750751198777054933455915060100025477274432308206734378269188720101715248765077520240405759007695605706914307403117048546235294585350226857627500653672069303529158618435469035635243429443783908843496669237090791780554405155259549037614759291507554944316007087247026401470167185447774343303803690285180074001166842743651602985449730878610248264424448682592741749943995077230738240149135091378208536348576434359290345397443903759200875642282117470966610076392629653030938567337308840268815362053328832524962153192071361971873290289360252195101292647884986401749476685805302048983568292016133320363393912164773747130197325229030136293287937771332787973743560991548479439755411931275323250974800716899056368143055547573377640779693643955138253632230218369532584818927614533635479382767314171712003189949172744862410010981079998509984698465081954302133623811429076384731570453716004692742649082903325971832769564847069218432700318801307082232682028853551957801645253317220835444265296072652050670820534652953107787563575319493071254201269960803571687340621093951554498349601661107665506828567995311649595606370320508495982323279763024011635459022639158626258723935856667575212001545094922340562383170320991063405840379661232293788327914003635437033912967335755320468428950224535588350361886994205396787477513303254076956684114476724480733278014798390813067549569029304740882805004514702214671635573258345201651096715221397558858303512147468340188160983533308296418928108088933385877241923219729286915661836785156300360788035939474414077549350669263741283819104305472966487885582556508819397223370391172443626083020179106821248614900040943195060558586889054867397134435848323988482395398413983488171080093688492470961090178275345177207319687181455598509674083352451713882527568908524434462694988324740263500470681270201089273001717039607351998688731755917646475937450292030605205581366575490824889230319337558795484681316392581620952934594869800933241159775245266402249739504404555522951795102892015890839222369267652850096275700772293997815474467883066290471913924087937115321651139350509075871264960787693262270550083209778229731593833086222164517803938940451446291941338182830875556224441393572948588945340801888774399710382333465980488452877096289533973705442746053249373529884868511725276753393503215871733949881140433756243773068889861892796981736322952938674698975254491000771650501865921184436343507625457839860458952642591443742305276452422713225902735202247633611871918216090274697860738320696419956727698940482168575554301103412957718619766917568998218736154639096241269629644602255092790472094162284289867716583108574598735040789396194564496177804051986364686483552814527609709453432591304198222192487620469087222204255386820975495891165552502887377580722224299258316812528134703081742227355117302664619138666666875022563153283868723031852796482102628866658582481484578533141487400878935741623827272220680468734746722610071066235295868206013658853447399549311623244613254362914463741925989069077451424548477360701387709633877570733810198721354070708068951477481849033776169476803704359763406709091922946369892097887667438490626991774733691863916556994952418692000056058752204599614770077710913501036457334656160829172375480439873101767974849884547145165873427189417241879482414080542195503771837091704700625330666704566701056003992891140223470782848595164053247823537425478264381251220402722082593283307386722548550706633325868362914233871740824512817647662020284092320863096198976856255322344672278634965138787362523891487398346386838628042980849885991590848721263582020494049953509536064708296772940652057435460014340908777474)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2941500292524776632087035253249,203122561411852428332896770,99062419972,1743231160946945009770731672069,3723878399419406515654096589318,308303240906033340366393864,1881880445346907620353327534601,101211345418,308304126367774272855413259,302259054529800367040696846,34536232493505190302224,2436495720376259463441191571985,2466273982050450724810612576786,36749283289814641971733,308303240906033336071000598,37634654943360616010264,114094805529,101209903642,3733781915305984538622387294747,691534197451538212190534726467527252087326,33650104160455031427616,36602664210315653419554,24339961175909654795021939850646052,25475914766626949163754738743677478,3654553756333927461526159757864,30506001937269466253650626960069162,23041728504950476403144989771960876,29856974740725743986936139547644461,696982703330798953934873850656067734213167,696982703330798953933988280747377105998386,30830530399284500837764638853993011,3109780340941191454815375233588,28558900509164714133691707377095221,99062551095,301058836456188620449813049,70456386216624323759461067773664432701,250276129730064859008012863,2050262054748691116086126285377,23041728506159402222755218484400706,111946928707,115170382404,2773248033166826051060619678277,461828554846790351815905863,3367340786149004507199608328776,37635916008439206875724,30992789678531565930422283925426766,3783298311641415349487571767887,30992789678531565876414272769593936,30992789678531565930457468298039889,30830520495764186554687255288386131,250273620774712451441103452,116242420317,2436528362258832773967503987295,479948568225676996370371169,252571494288321144833046076759068283492,479958604479581744309408358,400169500385016218778800743,70457359891139638563532955323616924266,115168023147,696982703006230821012279327862065770959468,24339961175909507221069350174233197,25475914766627096899847914417197678,696982703574227489305465605738508566008431,308312981777792938081489520,461828407164757958756635253,302259497341767518455140982,301058836672297609680687735,3733752895034952956850416652920,22717170333583424789525594194350713,3783299521304960605267365433979,295005647204108173386584700,114097164925,29856974740725743986936139279012479,3733780710070000138491606798976,257528946778035864895001220,115168154245,3119720129029576518541408604807,30550834871124761023112,37635771961429442105994,4594210436187886220,2047375332365407694500056957029573159162510,253228318989209752806616308309103350420,2416716485631858346873209000597,1257898213499594034883698889370,195868859424670205243167387,195868269128859846537515679,162182611202807725444885243874862666415,3723877189608053071699988222709,27585315141253940271372237661836023,2773151319101256880726643184377,3723878398533908723922275439369,19797899906621212106205535578297106,30830530399284500837703066202313491,3723878398533908688737902826416,116242879453,6302292206480982627924349390856067688116059404673093637112,30506962682708900523342336652645371,16877015052288510941181461179929599]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 20778363668221640978542824507478060133341732665337579627867231081544050855454259971527380921840177545951497902175052865811229704007365995262561334131849180761913315407773394148837680819239687047197990054435174698177596429634197144670194027070164067099713748939506010715939988423665258654327344773036988821902786610392840971942932231898475517027309407965292213938578108178807951767569251423339410555599271059880926924331776299449049072145992995937079659859932526983707649793506427027256447658228828368606685805293651750389597153346855403671828730773188631971153992256860484234450849665266100784055646816489556282685170493214883276473896936892287051801435862464210754371692777755625940774204391236729960381923878697651469135149592295620215541717039971821862735293627425916451752672120534560410762281861744756321501666837281289999407061986663526342250922830700772545452841334050705569468635299411562108192638408411603537199790179586031114089861054331994864992112910308238481210774315100232532766178319522613925057718165777042526202054802114924872175325216320003235437451104908326877951095837713212559802460183071676496828803497241355645513130818886677004621893820093492046347790663972135445559934062638034041650013027951949119920919027550225263796913804974277825888295634589198605464553292826133245673312945324112728818737294545237400340565533899645907769688416467022731236088605619243512835674586969384282809771911716391596423643246587678725160056407085196969670059461021411061634830149076475452731236228729629984483568501278043074253933953241305578893056723732525681158624484291542230322798585456054829772386598147942102486983217724879897948193708558915420376900930350919965656098592856186108859693585000646272424140827264244700732166615354002118741825423061716609807119024653466260865633664606585696808132062062672347540026336270163185386472908212422936519115803157845487855407489252731264524662798975892751828187838874812580826125913620136424351801921441874220831462773033125253793891014076525240377676743014882173813698385385538525861530081189604106285631798824707111676246748106559849774454547890734980988679478937748060733236165835960477773562002152232157874720111631596186613718665901166436265644359083857612920525565906115266794275131758221269472746316340372492257800914116504019146807253340274346321561557814919695366338868574470093521586380472451837559823679776771217478086911468862897849404398503126038898835977762219192020352704690750649856544822653016206933843539671818812178777443885478597195291003985540233393670990993723539392313478018026511233496570212658079005354968109658334092917865319243016636477623804019345015838386117458670286578783947688477222691087833248103060606730822695312931435020304911176037487550974804545473389754407567478218132442363351884750173133038707455614962810597836882062326524116348965278441915450734859874172124480601103903765349146389590339628227326083372109882693359647000090678733474493208645226097150810987659190937515519023459826276310965441953799219816411709241730419722232857587161754996276641319337357623559362527450449467080816567616136166684029800768669655728215718754888691184252707051014885)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30506011840789780536692826151097425,295006385145928715806053463,30830530399284500837764638585558104,1911609144309554043844301952092,3733780710070000138483015849053,28558900489821458297999871284515935,2416692306967892101700038825098,22717170333583424735482398665905389,3763492480676610742045980366062,2466271564641623431916009690351,28558900509164714133691705498047785,102282859824,102283121975,102283253048,3773352469772257303686535320889,3773352469772257303688145933626,85080734143396498347589266646191609151,3119763659953011050723554497856,2436495720376259463445486867833,696982703574088768684406086027454928885145,115169990091,93911472059502938805883403773233336710862141298125,93911472059502938887161609503943744040289753798129,23041728506161468258095874416711154,30506011840789780536692826153063923,84566578676,85080734083956028483959120700346537462,93911472059502938805883403777070259478193728034295,249911658706662180852026699746752861689,3733937870869271933228324132351]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 614269081882517298935891851231196822129331539311020342408727129597399134909837832308794525188984776409421586540540272142329483017395719020873623193036214094177529863456015246621729539905017337478411491023680801803419591132909343802851342096597591945971872200703551204054393248870771053749594411475679611629896333689319136957298935954172564373617403675363347143132149503137207644921633670005083691004354462412350538598699010100926728236283423884192080552766559757462175274774394205341417486859599728000511480818120177334521783792144862959605144634277345888242929620609874562613310781893732236778806784107240626556547631221156974408421568981986541416971501517202922974216035423227770811025182348114688635472410885294383423032226812528176812437629342357969689080866228386373431362529900417683882700711401706843907341180814780634657242231208060530583627597412480963976729211677474138186277394429064413693671750055074537548505179379224473379852870849319612302815682769119413779866477007651903504170541116052373372278115269049275310373051148036982618121328361484535436376154450934805068794398473216314699094805097713703122095422983327564420794867548060652819051207610364948033398673672196922210229056272331474309412351560475757257594746047605890069488814445019483916802943076864443655519401160267201503118493199591349995665259564990842815345595568760881103980932866546581348320805503185283557290071141666876451516819503066233833486553269449452535152010697248467629454162108496696671770841966462728834067348758634366614577025296718777503517897093641310602640874027314029917434108694117323229990201616516174810570250881663717042856909049758420004524866738805168324031424629465759896020061723466730568938395980269185034970513031763487920789975628108595971825354291815018882164512105134322921842913140019127181057168590075658639770390111203035070863977581986376786915221005296600467006925576056675016137752190665435330614597044528764038708543872022295480150521301141659335949231262049646118178004608376735921279145550886584942252535601990187558439377671337613011325656777052626537984747704527939268171462434405219403577284170182410033039127211720858934036195176032093448437103777782911923002314469914007281871324789651500483004950306992989704452456077454101005107163120997265952269496782039312551688800347851937900655141977532390945282315329679002860508852632141528573700719734198298899405188553691564083265162206053370113366405106907792824418394969993564078809067598991112992020576685153168558270783748199882543048008755036918462542879590002206036483981754295337957057490903889354557866784732289647154872835097639378787155599756642471023007533985904867995549857694108826258830815567121151207054347973686284274100786746919911820607544471027174402705075853024961751465689946650738697027648446251743606325991260172372318914435173145235975536132237517355160014255967697654816383116514418142979192034371914166173606871165830592)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11463802741638542334702563936909952219444844052,3783299521305122734857977959957,3763492480381408725488492254744,31289353326164871648793,2069166696128345225447508863902661367043611,2292419178002394448254877134422637060822559,3109780340941191465814249510432,3763492480381300654490599134753,111947453986,113021064739,36749337333016075900454,33588938105376699823949706722874924,4209121870120538982411681273389,305885979580639835958941230,305885979562621034839184943,114094020144,113020540465,110873253426,295005647186089369313842739,302259497341767517918795316,2080014525801965717620751525415156205393462,461828554846790343225611831,30506011840789780320504639868671544,2416716485041508486718147040825,1822468994867658184605565195834,24015571418791378817272311907096131,24015403004543193405155310282774084,29856974723800044570495402229896773,2436488466673677744486849549894,2466199027616526871086307972680,116241765961,23041728506159402222755220095014474,105504740939,34831632655246777521741,25475944477188039748974511996180046,696981373615926283982748220930853237167696,111949289041,2466271563903663596975080740434,287123632921345234632269049637967238748,30830530401702795198825277953578589,489630011036498777707058783,3723878399124258614864468776546,191033302134723462655055459,30992789678531565876407674893997668,2080014525801965717620751507369967074842214,454574999821002989960435304,29856974723800339718409370964760169,379620269776376397172643434,36602447773617727247980,37192743583977506772590,3783299521304906568672933287535,760352082998311034419909113838134040982158394656790208,90623271351309213493333965447812146333396824463057,696981374102783361978372380764608531011283,11330150684376379159741045083753889043728766701,11330150744199752478655369742919093845505611538,11330150744199427563914956907231990612365383445,20852456466292380310581495604713238,116241962918,29938104371886057809117016161916845,6302364049882344323340862055246193763575704716936555403194,696978714916565614411619260651752140183485,90623271514645414229382320362117625537622405224383,696978714916565619247766071640161929795520,3733767409819642805337719969731,295005647150053973879986116,51628745605305658506665798198422532368210718726594014569994186,2436495720376259463439580764107,19959772940113096557003625862895565,23909826915584906827727,297423793991242611088889808,302267467254038449236809682,29856974733472189105270564448540627,1065678039078857287007594720008810947028783441850046421,33649779844097590302679,36601258895891119216601,16876708012936655658138089841760218,23909718829193849739228,696982702356688631741398027796764844824541,11285538356791257764309948971861605870817875938,18287994119220470689261656782150674754013468646,83086161844304760257265753474571835369,34684040540910610683883,33059484033738884519917,168166733777971049906583614693181069297,257528946796050265823352822,30911660040116959194711885888854007,3773371812585659403318149388280,30911511464333503476126556770310138,92084772988640117385202264488294037971113740310527]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4203787658723690194074149146943710247837548266379156844792449893508580985227085034261249025684275578230336322106916624478978099964079008807442208093488850702922356996608739772637403762229986565330297378822831503893180806712724905033199882352203446083297431875270527539922436333390769976395192284895192330893997867923788847023442051873165451369927577828679861993769495627798364142457911752946472921306065101715457705657548803688798896254157609324642606323477563560695123008185023457681063227366253543652775650311482038595935361606128408717246717765033598266365460674809752854853413892326449434471071642314942962901871791202376470768269403149339075751138225528479631984610234429276244851129385466725649041768227472675544945821637398421417062431981499044738431814681954743213661225538919075632142828424046270998649885517781170485240536713548639916916500700291015392986549467466942871715715819371034307896655021991359430920961932419778592013642522882941091852794898930757692309820579166931423472070937423706985935854517850073703209609901636249852435013056300394026514656021777848255333873627439512805878249825382697392174629110901835887663190028483843798923693818944650458723913479806824684183927069602529642903669174820623463779020369716293189259447850187417206869355802443183073171126824952339077757128276084466428000020091707169024343754675703354450077972631712362691805567205131411434789282991995482910593027488223092477058846836136302258932460404540906209294002491597493777554017235197014895557458164933697226666578412303036132325378110858796647936253433998617699129976778058711659644273944679972152833670990973927038758672887433627139418017803233842660430607840978889376342772959308778471690904995380946240562399895238519921550011253588812832439694527990448026314975170234886163928427384267631966466709285694951764848580265722528407293616060968875139983970654605650993207319252077469991138335900210493041937094930132155013174655230930609615323174434577820154676795060484617953782818882936215782440291905844599251569029500819709437086622307434707480517361660619646569578909718931357567177373020035524571705365869051621349552089016859197724420627205242213613851806280657876530198495608277220289184047134003851107468675821133575249874931435925664936331465453208301722234535500004915481754454917811891810142690206940705092481047005488252049783826026392988202448524073942766491233831631567580789822652844270430172110262076165438734415341478362803804128327193121306223262539085477028801438585859089004516105551821843243258652586957956309740247394846456993020955475514269048775097395105675862872421088693581319628445475025569890707939323773124290539051302901162687933375812870272391294312498888032889120209999439026036135626129531155593496662436251381378844758311977370493681178801656154391580846251803709054217028976963637475580004043681225841132066612206489375002189295279659716541655055781027806613531022644264220107022264319240884058981396875556045087017597098904000311546650191924205455763232236623361291800311531852692573807532942069389169064942753747834552791232134669647953604162683530907845867672222090132026445793533)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2476113429001218344082526771202,3654553752791684163433583876101,2047287610132941961640063589765034485422087,23041728536384761322409794609125384,15603942085788440070923151280062709932258516942993146634135402151320063312697172072461,16772098722737419833344466591986353492928370807,4540129834176256121,696982703574187872805471228387572096931965,23909772878986988361854,32321614270791040505984,3783299521305050712447506159858,31073859817234810200764180098619635,3763492480381300700669818607860,18645361319413992177233466926888815859430725877,256314707179050564649097462,11330150730901793049931643505905690083723745633,4549820300882863947476104755983373238981040566,37191554706249824999865,3793203037191682791817545259452,3773395996563116707419159271869,3763492480676610709047746140606,32026394321216353147328,37486702611429177891266,6302382017585971565276389678772454055669228352711917803992,470287197922664710911760858,3763492480381246595901639006683,2608796702642089257542773258905230573829819243991751736435547223564486236062095843,31073919314523892691380247563409893,459410703171527897864083943,162183666145628865762756640558666684905,51628745605305658506665798198422532368207766274749306487708153,295012731564574974148909563,139587412583430028031591441653138999771243022883324,276870726549887653323348478,2812779908058520244229383789055]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 47785508106077295002659622490600605640621322662697194777195187655372268295460150074377934593039332301708002227392203835080726832016404020171950852283463444677759591310906109740343992426916170787448764298837832269733690651799225107850967419264514822695466175612505837589904144390854542417061881520520391824445621771631960604479264949305964949771313009642684288567446660339060424471303556258326093374823988995480970260542225743426196438150598530938337778261051839095974968838116799084148743083570707296942791140755292181969703215363027908477016327153260103383952370383653568672021033654405446314941779318715980783271649162835931384358393388733541167091287873325266601273712896396621828627691925902865104137117294383694292779638134536457753023541729042614228702420547686545469016119833051980080280639845763875531591688607086414009510175272197738766241068411029415883829576941821796952342438037727945493158582084694993678167000579935722786582854855145731729977095694657612125108099732890985021075517444116915336830139154909525590351781274595328853187575090882008267030200254458063317610487332773940150476822730245263935385684959342304772153723634621002321112162978919871288921701537496892845301841113065371253152046236395483921813930427533087516661965448501449277578019780080039664962997620757354077995088711327905547701663130358072980815300882625812055960188625499273685847154333764508223041904185085455856334054323123053228173525256930725469789949715314791621002712646353643619432152630335704929902543823781988955451195183501316591338531169377482351329428961981735428915508549600910862689721465567432120340999856688954297416969497041846894487845229470205649355844172190680954056717783865695933469043617282090740316146914574221584447512506015521105738783219352470264011840541044641782915764010176601334323550348452699240543812221388880352410466744698731253413511088530332170411301060024744412763172422714191845012243245276885375658529496909800009579294705227362798237095394899370665641837560195739472079210041569947299380295813967395501771761456472218965692817168888626073036957733546766476297956691692495404548456023233325137401181019346238763970762085432918225505314373401378084825321158080878216307293118465032980966732212849210846109766568258483585985609251487667213414025516988216853034325009087569751925740807484206025295695290692868641119856133751188437827406748463874502993913040442121147294476911027532121958602597681862015661748679616054417463448122095709961390509789074851552186071004125712179690984479829539827026521879756675020571224513994357539535305792110989248344213657382319688031851546668348543185468745664806404795081279274297462297997812235573925371879925097982305505492211216755708329858928959787941213630577865409265770665552694735474586431060522999199360859219022786874125106324999110963628838705374401699631889715745940925173477205250435152648588288689715841524353272672503356589053)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [30506011840789780320504635842140672,22717170333583424789525594193959425,680637185043761743939122031412482794527376,30506011840789780536690616122514065,304684728561435151883967122,33060384698677232179860,162181069680248259861680166990502435478,3773396000105323967916474636961,85080734133505069652937873131429993124,2416724952245188739340851321512,10385831803405642649062245852814001,1911609144309572045044376443570,15659872394787220599591808007347012,2416724951802412891149093477189,244598398151462392337370587051221883719,422945697596112927913050933537046258926924208200271289044283333482,422945697375388661370980417479652874376955381032268377040761559923,3464771152899306606385810645333438263721211136269765033585577695320985,304684728561435138729614234,51628990822562457322610602774434365500410753501168101299231643,28558900523671824005096054224493483,127827493537132507713460843127737657488817921606929469419091988736444624927579053732830153,3464771152899306606385810645333438263721211136271832041714747719457778,6302322144247012275083873314952082882870393362407600069619,6302382007354300432542638434404464535309487393608224381940,51629113452142761515822965255412071064208525475574231787281397,51629113452142761337384315956097355657405369958726772857412598,51628770170146625147979690881234372844704396383133483966831607,6302385008913332604373582083238192899262131182122221083640,6302310171625420832587507662440739323087444468124288982009,6302340103178730383810011760044958323729623661752779971578,6302292212328104383304561481285944219862987618950575463419,51628794672114519737969238366177286130977751814097630779579388,51628990831543750571743108234596761370553255012705270280657917,6302382007354300432556596139805155192014236104910861409278,6302340103178730383805358650614759658512674939537638988799]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 997195621064364104872607238356012165742227492304385213848954185458230995790872372940003616419207723548342591890300960918419144347805577711757236332915275865627121109306503890571422104798932152368389693377775720052817327575232676783020506205690620698644249016175228872318346442142208314905825200090704098816460488889822157497860206436788611722232699491005329334119573331482244200683032071050049063579997669379677880856816815359489858708966490395230902766459256391130140687959017563620523211147532420076325017539339269606003528363284171348129320017704541163893275976395253949015951491522988996955938921764655127201250531716792208981338411477192852086398373538964762392064402484545635081851192769476333931249344263393049591341231148333076270519645250427274059927946285812994438897406083765804321952693538775101543435465567287257148003430093266380947032522291448641819500080651344788101134316235163370821890136766459851569777548097872337494781138944425798444885647870638126993726218155346746757918532194857286040408022800577034236113174141894834073436968664130574008327444885321942124434224464028480832315003411205373291989833935996721390612088184585257330290281520355487181736989531581760997196796443384964124819218822335432974967710102392091800756745939264721013936422026415318042332774555064236333471893692315152844241304194399143257542411317127512170988204873094510927094471937554521548826503323967477061336774963585281872152787623717792096422696103287686605075144026905850370010146140702908966886740210312493691410291893771326690288181418187444878547823964136123254730991020888772554180805585585082144863358887856341412192663846614030857616830805539169703836010451987864185885906095631580346012714726247247285788104053115726524115486293791185635811355301912772771791345224739826856266587232022462166475085226551351529515798793081764232048091307567870247187045562987298837128519859554390274281943301663647913579235442438162936778179436267757499750963476929459754583835826985379990497542157525239216457105751606568622409611258691093435760972346144996955525523457077429564585013679331162981438516488162887766416408880391422885866299751572108527139423663632865737209054992787015534157548064600864909868759446519832296779947018430791142394735100214604220950766259602815379952158392610269091960193072908288368370839151808374589530900396143320735670744246453820614126169512753326660877868737144491059773335221555406171426942117768433548712087605104029920108812313531774453521067619998586312503552519932218244052687636128239617714234519710649467479855641245546251445643436287065325846914733808820810007016529254751519992531337255426835359374336291093627217691944789394685146898797399355178310297376056454691674031660631247139088619295854697447808336359565801724245096318248282703889172289123343949520301186379735689834266941552820635450322013314568805165462760626816971060939595828743514329549514435661318275324652693429872932353510606556828555490)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [51628524925956544166604236109699391001258247982471568466287616,391706724409732243803741185,51628990822562457322719499779206108155388046975368681445825539,3763492480381408751883483225093,3644650234838908650420291542071,51629113449144123702512257993121688766718185962888440629861454,276870726712037031118576720,30108185147923100736593,32174472685761461820498,27451601799733551111251,33945143970446965808212,34535655962384952007765,29517817271173190392918,31583672463447323909207,31436639013189729229912,340930363327552033328274521,442485446296811935570009178,336094069753274360757034075,336094070185619924984601692,336094070185633119124135005,319167042135229309839875166,319167042423459685991586911,324003335781555780356021344,355439244482743809409621089,423142632894712303955418210,423138205676134613663030371,406213243949297436000263270,301051014243997462827768935,297422908529495076428684392,297423793973223807016082538,1257898213499540007081870236779,1257898213499503969488221248620,3763491271455481050856539724909,3723878398533908730530352503918,3109856503562975099229216087151,30911660032861337989466484223646832,35049271596843900279592537636478065,84415795567524424396280674722102877298,454574852247050402700893300,10385831787687244639828752843971707,493256788495342665231178876,493257378863210619048631421,4120007120223468589941995543678,4278468280955347790035913350271,4090253029095270880087980481665,4090296556919147956344774663299,4090301392622498481251604569221,4090301394983969988251246468231,4209143638755366494641562393737,115167763594,115168222347,4248757717651027156438692469901,113023032462,104432901263,105503956112,475112864947218479671549074,475123491568991181428038804,106579532949,484794307758040261008235671,108725050520,108727409817,489619974782594029768023195,109800561820,109799382173,109799251102,109798792351,109798923424,109798988961,109799709858,6302322144247012275083873314952082885379150556432099089571,6302322144247012275083873314952082884198558935714687786148,6302322144247012275083873314952082882132523599459218005157,6302322144247012275083873314952091348007461811425998445734,6302322144247012275083873314952082879180071754751134768295,6302322144247012275083873314952082883313115220176629308584,6302322144247012275083873314952082883608263125355982134441,6302322144247012275083873314981807953579409011169450957994,6302322144247012275083873314952082879180071754751134637227,6302322144247012275083873314952082882427671504638570831020,51629113434178348051395414889117497474066056981725686504266927,6302322144247012275083873315070939636407956390962187902129,6302322144247012275083873314952082879180738302891028552882,51629064394321040342951947422012628664171886034168597276171443,6302322144247012275083873314952082879180071754751135325364,30255578934535570726069,34682797512225863113910,4863988760683453625,4863953572553268412,4863988756925357247,769322778486972757978706084403155720223186934425885890,769322778486972753990210780842714296293347915050949829,769322778486972757978706064581607981821726985943424200,32470161148247404027082,295012731564541987458784459,51628377713584380586897904172639919702650149977937910280133839,24795342688717003562197,6302310171625420832587507662440752624518087186018091834585,51628377770457986454224739356628429673030874904384561841872094,2060145022143449308805405613279,30506962616218127946426125511302369,2416735833167861145145346497762,2416739461273719756116578147559,3733781919733761615448401386728,162184964378319165392880931968048700652,20447046011897116604632826269277422,308312981777792936201657583,3763492480381300689674971225328,28383135660396857411760488854993005397420306860945945740400623300672756977,3763566225299181187015313825011,37192960029468036308213,167502525477800362327216208234809531640,3464738239794979691823871255800911583745026758306751380396124730203386,460619628919076135833967867,696981374102832883205835612903788915727614,302267467019820483630144768,302267467019816075650637058,696973397598874853089400212353379520748804,696973397598874853089400212283006481112325,3723878398533872701730917555467,2416739461273719753907621895441,268409573888093161519684885,229723062631075843718978946,2545499727155761662119159405957,3733809719270985422684650347991,6302385010374834263482556484381939393486815124821642747353,2436525944407211570107343936986,295012731564508993519984091,28383351377824835179982517836442622674609209478644435923636295500721200605,422944491926656180589731543670748013041219124084339855405952015838,94767062495,85080896313483610685307660606423375328,411048357058066173695499746,232516304018739833683788951700943182887517817176416319807498036870937935519206,422940675326108631479601883815834188657984242353812536341126454760,28383108708682132887496161926502603426281654785354531037972479248239435252,15603489975566956773140014831321999387176287053882150804382538415336876723081470320126,282471253776733336163952519427611074047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 50430517839065797948608319339673232270526907722733304017879583146472388528611320152032454580056643294733247185265630312402081674906966337341928474374000172175730533152581781789016722416976757718495431993730882853555836660071930776315239945731535981908352804502503197140116384843233678353562902530375533307194251123519645192952177792585918469912408461884182271918299433279002680654925108050316645005127938987359315871996120071173893092845209169998872684554005648773000934658821943178152697605536038863365918592191047522896565798541023757854782605157799287175123938843184720675075750976139589854281500782292183705988390500241370662943653588713727834687385726820023528368203988287629808807412549633999638269423507389820631630161829937865974349257304023637067656920746171319717720837105900390035153622861749280707146450439491300136119522469056634827299525442763795275814877998956418592262365929859758396113483273692888456413652466552707792876791735890713226349631959021641057063962068712634226841267019837489059848579094474326442525401908337992006937755457067719468364218119012665519591783640093842138498038538937287819823286776854917247296919754846840625818916555625991251938617168207011495249824757201769126070850748143285095793339873585063897294790472948340357541254517553664379931921282487815999835615206062866408961054513894744735799064903855211231231785866718446571329418268964317796313033657709468864546662991802408693330104351641549523354178536259389957491147782298648662682589341519904267101799147377665793544058053970023092391681578860791393500864949428900957559317473428380330606519571271399390152548917212899725497555836227579471139320034638157998101027668601203482017974662994639641422509158502507757594020461786644347772119885961108030281607095595018929254099494597559848913037696377813283015839417382276568204429519278469840126526745075543825439596239256103273407482466946246372032791073702933500506518644054359244145855669714205401724651380094781811181376808673785391757962142365075983754785156030773263968920097756383538489251095524616302330143754381362805001448205435816837822021689791516830356109625583683168714164112991387776478349046889787219523037191229772266785427422245529092714162640873042868318760286032636241303410146858901230731853247858808669101329220593675395337234367443831071140816953024168569282352200605773484050151801454093210067677189533279992307421810026565927427216545605856980648674261706400552867557346614805303878997422597475394838161876974323396134212352729588242565523421551113271878194121224044177779407312783032507130913117057466852499638505905695942190148282598354370674769844431649307268409420124440151456611828274921738296277764142543730569115118625757999303906805181342860086673557806209717530754330216308117271617339363310509452763784600800334482921240821335672852890157499142206378440617450046620470289402858663119057108297967615189986188818612819025939910300533650848811547691462151581882591098023437892297624875990422438448307777443898541654905443879342689062615800208174949476956149592662638197796492361688368162359161045359120812392236845991494132793302446073970887165104754022598875710298273500884329255748664119746341436253361391160515905266524367834976026109008222252412093301616252071521669957382104760626413340038330415109008102630710518768578730544498962133840174849236420110)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [257527913490109977001729608,1399406601462274136352246328366729336626837,51628500406019119964448460862817068583844094877836167299210902,217629671319171209031491229,304675872664733015638187678,2047364697973484414159784232609026472025762,28883389355890008650011861386043044,10170294133399294109311005329425288599973437094,3723878398533656513547049148072,24015571418791378763220315990957738,13381498030712307042785047651804324161397890734,24339961177118137820708011818655408,10304702164988673919436088834694834,71783180135054858235495241966531976886,304682365432396758633717431,3842681951956134581177951198904,297423793973217213433028283,6302292201365280849699766964937152019024721251325208600252,3763492480381300674281539542719,29856974723800044570495395517996736,244588337076039802588686110220977741506,20121962882626636896455767027883716,279289906678997778231402182,680636517184281176642360187802761217318600,299846662153940440689712841,769322778486972761967282596815665531950205299812900559,36601637270827585773265,36306615475246240866004,84415795537818699746357208496049626840,10304672454428764718536550725426905,4090308651047897095818109198042,305890702469599640033042140,5665048142198713684233763371006647496075976425,3793181271361012626553894805226,2357271184491735884367112216299,3109858921414632362678089490156,2268127411667122595333709864685,31560479239759029987970100188421871,357857391305911442713321201,85080896432399607344587011642351165171,6302292212328104268963038838828082075972035635541316116212,3464744821812497814901054570241066200249572097066738891826726119579381,696982703249649489134464017534816590241526,37045314008291889782520,29856974723800044570495395249561337,2416724951802412882353000193786,295010370201160965587345147,422944291231055125896776636621654177727830293319706325121976671997,20122596786517113258000764537806594,1361255759516408360197053730528824851635974,422939670229695221677659329735498366266418399342293168859255316234,36455018197933184130828,256315593253331624262573838,28383162633512784452453941294530363449251606549871304384642871881637469968,769331183504126182412069889196342117124422402944966418,914746799889189085788320324952080806715155,696981374102832883206426034821534257520404,28383162628575064694128939676828053959903187447068453542995908191734636311,28383270488108793130088656006772185150667681349952116201509541737435406104,168822178809387606603971444087015481114,295009779833293012843765533,3763492480381156550297638575902,37192905966481298562848,75439316769,4288335526114975498044571000610,14118221077468883868728607644393252,76513058597,7356864646146765486852375785961847528991180199388343574313,2416720116099134423836301369130,736385646435851453441022134830014390995975022057889585,259947093583189105867267891,461828554846816746537983797,275668145689535280325762870,30992789678531565876414268742541111,29856974740725743986936139279146808,2357324384901914691888170344250,696981373615817302942164531988236096937788,3773347633478683026015574957885,2693894148418124077380078542657,380830377250577804051324739,4209143638755366494642367700804,34481304692310739782954165007097669,30506001937269466199600823354564422,29856964820279730287453196325003080,24339961175909212001093382643949385,28883300220580402643788181124980554,36602375944750834130764,34093618750726335110990,305895130084535885419650896,6302292201365280866028667792359301440561373199428497088337,3892234614885201898028365324115,461828407020607583086944084,80427868191265314913304215336900894553,85080734083981415483268999769270230876,3423140386208718686,304682365954746121257394016,3763488853161210035830299434850,85080571794990405781694210867874373479,10323273131373531958878941419881065943535282471914682130286,1911609144161998110052523810683,17525824341162468728607610947968894,261155133526676654541414272,222466703393909317098971010,2386999880797222384549306310532,233349840089919731243097989,298631686324746573507534726,51629113452142761515790277544342281367360304622045840572587911,28383081740504527446761560026137069491629817925723726972980154375414914955,85080896432399606900892277393736376204,696982703330798934589699265315005591986061,3763492480381246631086010572688,276870726549892051369926546,67798741600669224645452894423341997972,80808419221,2822654423304230979103673425814,30506011840789780536712614946054039,30506011840789780536712617361973144,36602447894566155886491,275661653210269060995620765,295009779797257610433044383,577178715886279451109385750502753301634977,270830820106540948193812387,3773352469772257303688146198436,83086161844304760256977487909752545192,19797493857452180447155474391048108,631635859755516942799583184777927449518000,4288330689821401220373610241969,443686401555536114834612147,36749337333015270105012,696981374102783336583550101968689448755125,36749391391605303517110,6302382007354300410764566951464400455654299336127033024439,28558900518836120726619945607929784,51628377713584380319256290695282914920987477867848529100578746,6302292201365280800690465172674879089425464057695346499515,295012731564519988636262332,28383337896203787335876080668633925416653480416065108022935461813137350590,262366568391698090033553344,4209198039530868558936199536577,36306507388855183974339,23041778062448813709110373809430468,23041728506159402168703226862936006,479958309151519384916860871,297423794045288006176939976,422945697718706586699875418259400665869788784914199641738456768458,2476144861367676229619079421899,2003805897119490486601946643012169627082702,29856974740725743968868964479967184,362686601186334227162308562,615300976753017211059428764651775691268052,275661653210286653181665238,295005647204103770776641495,30994037586171907878884575243018201,422939670842711396956134395211901410577055686199399090562610405339,36749301299813494136797,257528356446190115056558046,85080896432399606901774991719746805730,3723878398533872664338930376676,67797524626382444011397843746247811046,3367337155682124784364033810408,24015373314535170207209913720807405,3723878398533818623342425710574,10142403270453787094221273487941615,696981374021653723560518189300762537140215,20852406948689923163450973437206525,34978125583382422364158,307088411101201899805122559]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 122799812649316651670870804246342068130059204284212121965819832191258639875876641834002614649673600326052473128953693440976624228154343077493587204687184481688254875097232091154703678760355271106584113525401113006091834511363065177395570382597794401872330713973892550189414970295989903686606429044146453472369983626032230851064655324333800851919773607188377933800271396338928984651477448107390328815168115174905984122840506115221652919372800473499788969077271894341896563461662233634089144688427686998634855358592755643878805978345291321267270573952317980926055729856095035119197046456307206865767878317288219735027245252304436899132548488223985550366785140440313700314096364708904518011713862578993785539519912693315059161528105196659693051781663177504660274253001857066105358080507985452768169221696372754326446311518457077103890446242249860858061560326164662740187275850791260598745318953578898136866731998041167559991768114812069350414411632937225119516401732366134391093061812797829215815668753471660970853146183949864779021622941720388925732574339798600875976408382392306655362109400876868679315415749021371162681190000625742067607833158639448438331106901782463598179485886430820170462733040582695099700108139598155554846723504957393073037647865407986729310645768337738450146190937278980744337431642176470733929794560882265943923004845284074968611828938993992787940538260264653686232696895399859548632375882692385582732114983722211299852178690443881904163095162596438574637598486915657452481191379613347022975267291434131030472375414262970632425579325963158047152876071259723459639424797927064237834532944759048358699022085784415051735193799278941090245077570303137945842125988066337583146851263189183652862479801110783861154857356280989002488258486421397704399040784105430854355186238382779808042850498596660643992224824096535034211899050574735923816086486219542424874007030558231079365123681927968407337520761675212251752310254301758821431315434243101571160971139809147564604206110363350148258215716677888142498274044110684864376261671836399622602012083719529696013282997138815753212886111755195259421510447275803194781869919929887841887908691903094432834044805662775507828996234873422282681855299080855002802015231467488262403036450920329587087816398887668401151946864216951424769794274207499795722939405684710637116999976361617130429474929323120343847319473721198655093583029541546817049772159482084644209346275059129097471973974567294372319894150640571013521534029063257159879126218478706957838758419912113448661596525694188420365957256081509895482236566400723098387760309915942876292598685653264763833458973080279961156748298069389850865309857158465727470837732451290562808699428478422229976848939189220382145413749042614689253687399630817028805699083297354122225466381200140520331484285110837748714727116101876879809215557606128787880922034908271756240703516757064352429035619017869324473719387351714636506620186661077592090179582525618991759328765646245114604836577769062567070794031083600751298932762560768860986031504186535318300733100337706374993411555336315119653264428660883791099845596930668985601564228373706209286982860422432474079322214279174451153493246886291986191505554712989486177740082353989828651382524310701797469982563891168132989418621417049237081356403361241186893237948511092796157996770533529702045034464141903088644994964902574413977306285475684260235888201354270020786780280033541561014152133652726934146883066425098531209)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [478752777568851908727480326,1399409921854628952238141696117887215247373,2416692306082340262380816703502,256315298033368850871623696,33059375901157869920274,33060384775652712030229,30831481242416236046875731857121302,252571494337873805696006006368588177431,28383337892913380823006263344092002198205233013635601434931922748793331736,1260165177169609706096111527340017896493736958324056090,13630789516704225927292148277977116,2436499348039234091454317666333,19797899940475415060339222150619170,51628770170146624880201961797760515660512487088814395066064932,253898207106926586700665757332300111912,4090256657200949340478120763435,2858067029547921554107846457452635857810652963834030652136812970778696,2047364698541441415172483304642159219187786,127827554060220095199393623596973538453081754660773775290113783855192040113674040990507153,164175317381546085392101686828750545046,4090301392622498481252409876632,62082439488402401265774517267381058448408341716697728479418756148390008282719677979931564436574920207622207643839,30506011840789780536712614140747968,83086161844304760256959469112122810621,3208861485036234814373688156428,25475914801685945668672159140978971,51629064364385101190351451529089353787852805237218812735431142,1764262650715851410049471647948659387778155456586413600464281581921065478655604575061142020607]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11799382929550966554462485718866710138118178169200468216224960840903416818459038359558714041835450163784032327910895677437484462687771364296901340843796445004918595815757020320219368145366020062723693156330864850886204009754123072205061304013222756600885428607125946344836857923437654108416804176184940950297266671366217185141127475200376928529024774088795993190947788565791967353012870002933378087388993703672249685245746804128795099791151043053677179241694617355468706873093866212670851595883043509426666524836646893363168499657819188837326914950877167530723851727622469461414629072007778691933851905105599694450406447347143757613765216386551744066851279931473426383911292241230286243038404162285105577357213215562332615863169177818807206492762818200741257885871200330256222376999924512043210763832483180721377695515747927285829025157104678184660568647516973667527750443594354094467255797119269153223892138943553395350920309090549613872547117282572646440838035079856670993291576116464694551147711184119150928156283770556008118556552995434071563332824414438533132346718750956039038271778039931509628978336808116124459905655844477511813909451531234569374368344036272051763570024578939596076798443404786164308046647934452863948253676946041717497388486395803712876355510168309399604196210708956193850725018802270480620885307116953372905108818478963135129963165065359912345676683459064015700025121450096366466450662751060516936349660323101583303072808854765719451330548489338454634014805154842637176076789602195696309790885857335597719362414832836342986205024901686812482055286012000861624106353562896028293133570302759433476513961416405391507571992037733803737715355656757383180240768996195891961832142791554430767676304390161508133141362709119459641457450755248833810382662956694176782040756157043709271603304204967323538731677484444915898607793764984047787513216374335928726042508348242309623761304435672501974595353685730175346827129272482113121855046782883889763638486120443986059151606158269812077091351081026777846394819451662810600444880862409469426837681984784197377612200133709349320750611747886433192900501871199737306923612710616227573000530867162854115083564248105090571255624069174174016079141134270279360700367885839120331849984244039239505344593996801101625886290990312693606165016347621804602791641852710867075196165151028969286957200770338403370067868173746377432763490930729836840669361842820292673344276273531972754119706211093094398409590731376935839158163686839253081921633857640516785289198769454526611076768654311298317733971719976182892634230118455579811273478566903695932681958253471031498058005167965513598439085444218501936959849105333474592755859139330740645581267710858094133402565764844934052425208696564507915960224072051599765620321251756655793521704973582491923395028966099950354430706983334792597453210989971638654)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [253908023169185270478725872963636601400,85080734004727865674042408792043954782,3783299521305122776650427081342,76513321602,23123185018779166221138430469644938,196735561181581219042491285537764320017,37634835091749663351608,51629064436231061562705418029754852748900081198026234220946257,251485055405562098671297363,33797822254624552362844,276871759909884328860099421,299847400960540079474615135,362693684952237913229599585,3882326258719940343936451814244,5709682301696517132684382637595283649372758890,37192960029470452228972,6302340108660030486255856820953082028503188613328935494511,33945143977044304175984,307104350061043847020553074,680645826161727554313344410589044968661875,93911471983273042151095709720384048590637021700980,33649113238778796221301,51628377713584380899108336952068713029344145160134419195274104,37340443892473248228217,51628377713584380319256290694552698657654446317375432089314170,47815762257045511873403,37634745028553745965948,459410703171512495842435965,276876482798848542256014206,51628941800665908922946366774292933734264806341081402579526527,276871021877967608932836224,233350725605710460357813121,297424236767143568129860482,499298908349725261288809347,264782796915679820830974852,251485055405562098671166341,411053227052551430178743176,2436495720228649453464509326217,1238086335987392001253194376074,2931588307957733810748174934923,3525804362961725590651708679052,2446459694656197445091262079885,4209143639198070324804252410766,3525793483957514632296224039823,3723877189607999037300553327504,3723869935610413561351290266513,3367348035571725408464978879378,3783298311641415384663353435027,2268167311384726566704895468436,3464762924773918239756117244067529035719993562341410561446871714669461,3723878398533908750318340187030,4090256657200985369275139728280,10304672454429650288379272804377497,28383337873165919941724498604902077681166515976173687855098485909526848410,29856964834787577992600490628916123,10304702164991478743359784409113500,20608176124192823071773857920721821,20040932297552012376965537136321438,10304702164991035931339861804753823,85080896363065285472934564519535354784,85080409535713575534448336886492701601,170826001006506327374966314484598219682,85080734143412215417198796830121141155,85080734083962073113039159651401114532,3464762926782688883773935628495352223712583058601697378284871156671397,70456386216586847059251190246918005670,249922448552422045979533735536020300711,83085512351595613066579389929799951272,2047375332365407684828060050250197219025833,1328590646215161207247715620122427906007978,128617809089700860333219428829049656055407378113458,295005647204103774530085814,29856974723800044516414816594994103,28383405286197628613111431275365821037933534242548945312249669957864301497,3783299521305122785448399152058,101210039227,2060180084829140869595927847869,28485195987986680095678,281713808976379604833346497,1842262738935684133750389154755,2080014525801965732132583763304575209907140,461847149182795861154800582,24340129601038615233457584094716872,696982703574088819461061451322748981093321,696982703574088819461061451322750323270602,3773395998924552176819246736331,51628500415009914044648507655210686394625754551847556325221324,2139382856949714265776266060750,3783299521305050677263940297679,430393531643407235837731794,28383270470007238369005657657373362773242197818043284158470388736809411541,2416716486369800167415628997590,1822466577016127052733388956631,308304569071606643158721496,680641838234351290371258073467804696749017,268410017024282097609384924,3783299521305050719057461847006,285340734711847580704875487,24421288964529243791253746905588711,3464748112821882185507797336341451641261991673011449824457122511234026,3763488852275622205095306241003,1101550599175946048341196394358428996023211274939147246,8430378666417947926366969288578207247971525619,103776518815936970660737555431400543907329833083894,23041778062448813961316353404707831,1053657921271349346095648199166322907907028282934043640,1388516896968739030322963443387591072293883,164844231250270890557542529320781358078,37634727005355649115135]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 124985597193107420006509629923994778368469513377042040578896967445893110886301107892424040187621850893315909975803777645382406294001683188171402878873301180471924747945155700038415387486693350325365573292070863166574477622637716110004539402922348246845133824482370713795384981809964183799561993293369650043812937142156415775043450444596314261669114200168644046781925669560580508113824547766650394165278372934193681663313396528601524806574640055543444329930951202197333151829582550761186959741362276926148396983805097237040926452413269371826300675295728823699666062173856837875378307863877410167334529255602842378120614437228834977604305813541628737650483098345921161781947416799231446682645626957081870475714406897009424200506321160311660776431586432655711905126548994153495880567155911743270588994134363512268473510382910017355343135114321113872245869767183106863086775970242127429216996263015128767068813039932956377681293722531526314049586883250293187859866318863725572063126433800439217213667856936562325712265211488897579864618936211219833809268450186509859906323737109558826143709595559028940900358850075528607132783595513107967965812099711025957339226210178325541619639260788747885007984156198981127714790029561282573474928544380558278859200330577338854418421417508478527855158304299258351625013028191344152490059618911770635000275486542094863926727497659059080654639408119373841591939079950758443420075313502453726457632936817155763666788603808932913355018025071093397987851184293265652693926988082888642163069860823985609789145881292312500092013596310567746122300053617648049337882981206025084881830882216107499122847286413074258534281532755548125904703028003582814067720802147055238668476285750577958516023059158790913698816302095544517782297189316712058337173165622945606741575680378302749729493657625543690367704256467572788691311768620292137924824026875738492611732258053860547311617098101231592062608003018382363292131268631321294450553418317607437851565418354624337218320185630233172320372132262366281976431348352230341860573827323554287609976968015469083354927303696420833548293440286250555238698803788129783768090692962431847141587504620400524881555695737402455529994189746127177788818030208082230918522179309485981282680157626540633186263537355427274441970498793145717857815602389559173452350903152728055994045889806093154848929705783912615165599658517984321211831923942836118000861151929340951585826928628561998603339339535396744845291565901039548958947337448930300122227736016880849717092809154960858110203688032353328174448998572685561399478599906936854637541466001617031079145334563482594916977990844050148119297813591982002752297354478776722727639066869796999613442416432844654126643319830984902030300082769818931358497208657226626327311798878506985721037113032771760562513655238255521220086688443926698671573174376393277889056359944423314666224538317376632389441371326321404182614675735569016249562273590841053222441803334762345035886417985457251850821949935233663648262181084986735657439668622245960796693777428740858505185740189896596524301157400664639093750686766778653047327387368495773175060940599343509486183055611002622072570322123120295522629224137528288961637475058252879610922429095370419385770045205665854453403224301)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1990820378467728456727159546983,422945898463323551629452823161408758853820313828492585411517260938,2030464684493664487332731298956,3763488851832612035582506214542,3763492480381246611295070233743,3763488851832612105955277448336,2436525943521749829174854395025,276871169560024181851694226,24502408684908899866776931010028692,3464762924773967288592891012272064032268301984444129233864831133983893,2525631029834655677144770389143,37488251812312496776345,33650104048291151488155,275666375576769522827928733,32322569069099636368542,31288920806856328881311,4169507788863406813614909301920,307100808070002313457345698,2003751402991008639111279139738506539574438,3773394791769709966293831427247,84416120086088964778120943507185509553,3464762926782664366838438019573449826498071979633625764387065941107891,10385851605610567035968202602882229,257529684737870812538512566,301050276284162521898820794,3464772798604976382410765439211260451870245272297871915329122970543294,3464772798604608565522025417154691417949309005136968240060301909075141,2525699947904559663630645044422,380830377106427428381631687,3763488853161210035821708485833,20040902579736923990031048924275916,459410260377623521054336215,460619481345123548574426379,11463802732333134919256688589032582098798880048,31073909396492041102154636983477553,28558900518836120726630940724340019,2614665985904472213940546446645,301050571432061099081246006,3723878398533872686337485448504,1916655063575693999298098441904903649043770,3644650234838854613822638236988,3109815400085126236027799545149,1812555803146926324958976582974,3783299521305122741461758977344,1306839162537352082585361711334026641810756,28383000840915257185651998646897368169707538339025717471567506274575852872,422945697718697605406804778834462037261644243796368616408504247626,3723878398533530359980925166923,2080014525801965701904715870424972638725454,1257893375287558382342231795025,297424236767143569740571986,233349692191672781339010389,1339503611224640976504080513083081382503767,3783299521305104727055732286809,2436499347153718307328715695450,297423793991242610278901083,128624633983424574551147841604515216811064440694114,22717170368644487329777069427565923,2436495720228649482054496200036,28383000809648661556158896724422851153203530190050293333430288668751439205,78947133716424262566799574260258864218425497836244783557911910,81357540782812747980112517398770608122208802326918972810863975,81960142549409869333440753183399009609553451595057159856366952,79549735483021383920127810044887265705770147104382970603414889,78143664694294767429028593214088748428563219484823026872526186,78947133716424262566799574260259329729824320981714423290176875,82161009804942243117883498444941189423469903823810369228514668,79750602738553757704570555306429445519686599333136179975562605,25560142364285994691200325007777445763736696972199905848358170526662161700946645820783,646734919404947558947222112348020365187373694177370068281830843760,28383000809648661556158896724601278892863582633797899162313134349985391985,2608796699880891892337675203999595855082328059308778778317977804719849892202358130,28383000809648661556158896724601344235054210913272429610473269047335265651,28383000809648661556158901109418504780143181965910069743148629803852309877,358266453916315033905705938451133117524223706251920788346928424820295611622774,295009779797226828402894200,28558900526089675608294316799993210,165508845783010271029999256279255360892,56377825827973983315325,1556470559302483325499294097632106497388197966283426638691960025381826383288238924900732183942,295006385145924310243321223,3464738239794268509119317221924193498451550875839605976111999502263688,24015492194255641885658020816921993,305886717522460378378937738,411048357058066157857318284,3367337155829698736953710192014,232513542632641835468053681966471996647034678766942602654137144531264991339920,217629671805639133624313234,5709682301696517112872505862614483629014394261,37487819466750417216921,2466273990020326920764349261213,664292329748109851069134687919590429304222,46773717312050032368526115316363708905743100618147,344562750344136128907027878,1822468994720084232015351915944,18012919148377662056769283984926123,513810151120622790387410348,20642761730839617980435437055836150438189586192095346322227460049507373516459199374767,37192671561571064391088,37193104116044648719794,3763492480381300654490329720243,1916611200999409928014089363216950677480887,304675872178476213652301240,1208826539343171935518875293334841816458681,31436566948994058134972,5709671416650001301324408101162603046240822719,3464762924773918233766151846781069938934102981512913841818632835212737,9991888190421782567911502359733920335821317573,696973397598874853084086703286658026481096,5709606073129982796464839158858118672910165452,29856974723800044570495393638950349,9024387426292149115675112204876121785485342576423749035471,579274657343784501690655370805927760746330578144090486994442528210,29856945013239101721368796059968979,3763488853161210035821440050644,37635645818847963882965,2773151323824055724554484131286,304670559425935047269852631,22717170333583424789534391629161944,9735180998358613001046210364554375673789976193235316516314,270825949715664147240855006,299840169602647393511810529,28383000809650067994782488918948661894396473726646679481284903931712284134,475120244689819433395430887,203120790380270973325944296,1663987281216199845507476792810,203122561970316361427985900,102283650541,680645826161727560357973508662190842193390,3644649027684030510063299110383,296214868171627981108356592,1339504276001264583296413718627334721578482,85080734143402544896157597950016792051,3525793483219698919139366249973,15659882301934312215355111972316668,28383337869873905730599831222476852452388460208176508062186449326730290685,4120018001736598871909369849343]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 881821051535638530408040017290791509308784061360357676060506071863278735715517016570285449345502182444569955221802586079712377705975024170432799862820082511974457131416746178588808034652256755405096025863598117532960862453910043314356301714915250810619687953558517549760614657861393099430102443042635623818821542726883006809736424079056169776764055330137131408847439191252971844405363610963648498932568076075202220399304200613927807681094508442790434701679609831116030758717194549418364775822207829004472500061306891234638863351587107601565837143554034422885690072475088706618324674698186096045065942704675817601598341773298830536739054375743463141637411333857927381169223183057891608072746518925197259016124902273699272115795152340192558467279068762107105644282239470363925817539833191594215596406288645838583342390046635029502127053063462770912424394536369816480733963434568158604636251264397380456655246610087886273943747828253805868331055506967233764172214129458922684439631914767341390186649137728826509434219580045404603097323772168059082652176229283828311972278811378937925590660033806395173778521548523906229429253686901373704616410158135170276676693885956358269519381792060784930695360951970676892777279159962438932916887268731941712055822379436779206763535783742616900998175050520950380255543900862651452592420590733503416717492733545820484873112246129940178314718220652042049557808602818723497265974443209454753636180675399287953661278189379379224116339835710793271815697394086297708413759447672966169128375406279259294841727729571457559429923286817191740834000409923644962018937964140819439447182978991787180753590064216956438335084048090395230546471062792692834872023819874549932318284514957458153956056891462481073445400084106679227902556888550281731842537729657721192912493763006794879024918255366141635142126241807320864380954644004482290228529319835906571843816735257509073459972156551245640592131872560391298027874397388809990680957234447245713382867324157975124550063533020201147532040891272941891334313596760637789161563612823373187832083639000445532486824337374761516394582735796489197864292136237839181473101579002820299499805690920478425864724357822277451222412547084382694577826197540923255183294782556532185672550339718279230885193846315210117823695517045160117074848467145946688811797955593290799053410659952615711975722827267785081770351591863317617735692632404286291043507775807772028269849780960432799512972262624729179739573762526361415348829443687425243848127482863690045502455043747855580645147659701668684896373115600265329823732247063867004183152138915975105465910148892090100124456406080613745561827503210264112263779193470278881659726933147325910229377889208504732573829631364932940422782928310502344509275539696048253907378921660396753405885952693594986707349660552462736195632102667774124505244164917822940795533759532640716291274045234395870089369695807989981188102555443770241878642362224231888205228717233126262346679951820513071972194814381506837357298291819726437146678545760122046255081529073153943462246690649449851438698594056357558855603523324542652315576150849743177339659516792480796777365618935959232694414855417038125400710449203926599660381161755749449117070534891226262810185346608191419514141275771583208639593755445226399902894021445882677693676092397535528838902830351770614265819397790319480093201963630046946179053966591018)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [502931884887518183662233088,6302367041576195928814754446561971274905958886180711212558,36749301304219057399312,6302292201365280833361560811367846845197554250618294937115,6302367041576195928810101905187808825530750474102714574373,31436548934595548849707,85080734143368687593267697174912050733,85080734143368687593267697176254228014,30992789678531565876379096182629935,2069085621009909281963020679366527894300214,4107749086650345016,51628377713584380319272628236660236968858721127329807396677177,33650104057087244510778,252573928227026243896474920842174539324,769330818128678732079719212135104759604455949337011774,41966082549763485898609319550035807500203127526625344613328531608089044547,3783299521305122723869572933190,15603882784858125808026228224798874459936824013294741760610196111581779751848365172299,232513542632641835468053705915734844356038603168615343591718702056840584439372,232513542632641835468053705915734799651094389004671291930270024856341412193869,257528356446190115055904335,31560687224565371868449197105817168,297423793973223808626894417,10304702164988673883398495185708627,51628377713584380854506846555007397411962644373904977443595863,20446778552776890976761374972978777,307100217017585012958996062,140910500516138316243015288225541138015,1904756372424455543703528301599481526033113894859204261682543420580282452734813794,295009337021345646195943011,233350430385732287898363494,156175099952383697799687161908989629140934050576407465198048474456244743805652552904812135,459410260377588336681723496,307095643287906451321398890,28485141944798668760684,37339687186570310461037,28485069849815329580654,34831578539479455082095,247859458268092163785139824,259946208121448173377922673,461828407164722774384027250,422944692965566190645282207859017326530041867712528756147374958195,1257898213499882300444222695028,2446402867910741228296811521653,1257898212318317783456016443000,2931588309728621241824291497594,3464754696045805464966510944503584322905541725835213901391470873978491,422945898267209031056001629639017718011931861283324958477487875708,2198842669479695075289219245693,3464731657776529652805626162264992516187795431453513839696354087446142,1881891329073755308344841184895,10385792179652536075982462998849152,10142413177599551355144972179089025,10304702164991035048625535794325122,422944692892006404682782895025925582185838137985005770511341758083,10142403264405468647333385704089221,3783299521305104720459468744326,28383000809648661556158896724422851153202475435417798175553850650789193352,35049241881443711800614141754648201,22798626846204369433636498041349770,140908553385004486398664453036908521100,85080896432375420562882314982115387021,85080896432375420562882314983457564302,253908023169185266345754480522927449743,84415795567515961472821514555293181584,2519868375346633054252372687471015347552900499485698144350034379634325608653334161,189998847571103921569738049027356725634561867210860272583013634811483191091303815097558674,51628990840523947605384738379512884404364431874527852043347604,1257898212762012445133373875862,3464738239794881570201061630017075409636278123131678253569937298073240,10142324030199653918879105344382618,19797543378680824523145540501350044,2466237717670549623838492698270,2545513032424336043826134099617,10884026937243897532069148304969246812118623913,3464738239794538258274102346602118156938040070192544198713172274095788,252571494337873805696006012978543306417,252573928345897506019594799045074888373,3464748112821882185507797336379568583512617778176894013113167334778552,16414731525204301903896495631259440046853859002,37487819466751490959035,270825064271948609182181055,4468072241212073666,301058835699517911549028035,232516304045719526606617334076141283961578307930550372336095123509107716695749,2476177510334555939558418130631,29856974723800044444341829394278088,34156845569445014835367112732190410,1047160340257867420601605825090331223680158055382072415675058320996468725270366918043650926287,37488252021224001939157,1388478348545416315093766335921755145414360,2169092208967068050114128488153,301051014171944261736048348,36602375751213432481501,28383000809648661556158896724601344239706833496307501621169503191813007070,29856974740725743986942751649834719,696982703330828668123036808334367241250529,51628377713586207865428768083500105201989083042116815879055076,10520321574518044160742742027072053963873802529840810206950,2773165830933891100104580605671,233957758542908038501125959753068193515,3109852884902137712962876286700,12489773159641803389255433968623826074333816558,92081026463444769424836391492198756046929161889519,299846663072683562106496753,299846662856510779992319731,3464757985848956384549757497641513424094157419447618218335955886450422,164844231250270890557362369942523750136,3723878398533872721526152505082,1101550599175946048341196533011340173444645951165179643,422944692671294110762259176426997237066131280913522695884923905798,422945898463323551629452785044466427098050136375600250693824718599,307100955878227854523049737,180784176036588914836150370941794526987,22068380863840977474162800867190542,3464767862091255378935330953579021171352273354648332590781928222140180,83085918346412105287718057150018791191,577178715886418113692707796806582042568472,276871759909884330202277657,10385851615281973592885236000532251,304684285605361614123312933,3525793483662492838916586088231,2416720116099134423836301502248,252573441568038000027763231499122255660,680645826161727560357973454610199220725549,2971186666981141018193452115758,170826244504357873848520233617451689778,103773396461130114621743603711129449689381528545078,3464748115433646906001733841577383639921926497388912739218497188833212,15603905013320425232794089361830412438634377835841541017264475101862594007358229620673,167502200929530090801243688399400019906,232516635369977511942123902096824136827557656675872584048828879440749763405772,299839284158931855453136847,307103759549111285078337490,276875449258699078823487443,6228804270497405210775146503354271101217200004995535513560,1904776276729999894732581626904149954450165728269881005116744522834007174248048612,35121190992795647464440964108836625686900154456971023863028063243036872726563227306387459539513079921137748443869363654010879]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 148302742860606365248533038185256267890048548527463653624054597323709539939489773600415112779015991290119682573325249836519442836999126888723067764657627538692671660344716077697439795902666478267600808681323870369171605311538412174935557198925589284678554107511717219137258534980988222343640996039072717299336255543940373229041403662238280269569249949953381317037652966262068543478126864184628488837604810162300549601638330936729824965652096468020951111139932577728041684112949723485743702948558435305097390204847767110931118858566513682326168390240047345012135773287002296095987807216355277273275144749973807905410530503223603017944119193257375840944058952002067359658031862271757506891577766433294856016441799548530656592028487478804561011649848024825626974446809544210900518514408883406294930006071263590619388157115141079833733229541436357641730752402010089443671777270607996928003252177553823131471254191440067751440576428887802037302834584067251499566062987342385091964757570285756031329723252914210654581614396721392897039437903178380099267652877875448308489447422035930901285918815414131257311639998501418055943717559972084436897454020195731616480321183186493416687535959444381451038845232522841091724748986509624677456177616327143318704982270496777552358774609988496655845010235220377681887096268700783403027424909269628808442750886833049699450897777223962186160197143175739175181948001227891005369708901028488479713025426696940716454264018072828703354415732722392951830462956401297281745623300994068367244857260631935922879126872246472710928710171009512674183663138225407650904422394614083167876927278804678780474009244261150401244749631467343972451663353254534020130514625455391368882105711556825194991720623452542707360076800571125033683284063546071968955970987205155799242700837267890212610095623393464129624483322893971037387530505473628862847860859252024527833955013676144910672990993690372605053335519874577973382843864830305566917534283860736090489365497944216644856892501526073495353312307182685837781802174118351159714716305678616887117713089261566293870156791166883385211062056010498415919910155370095658414797266599782685241857204583125532514307308042010614380495749487040177779406327749405665175734046022029558662718780396929499220882232512276985772316094479220520793781944840340057495570474618464227720084019208263392130132938295960941355011074812755233380460583307476896757276461668501647285397306041897203260013276132967930463184743986333253486381527309006023952062383149023876765383020295694508535718954636614047233859700215945311309764060910352052358905347815402737115618144398904089953947508715317156097598783600526401730150136925305549501616114346306381594735028214513003461851847218696507909893637866644706597545096368990349561586646313989784433866263810872945062011504141797178007957558228530466194785161617402997146422930434177627052378234863576192985014649970592039605985204219456823185569451926332227034826117623330037859690884792813134959717603666233266327308214405647671160319628623008183730294431048635874380535092030481614120835345932233107252466617952167727920680219588991247599539763615936987730318673920967001249541510778006339986038751444122070372299524145301950595146721277856570396248506912193782549378605534910621944242299578735256063737185392480841651674288432983018195823622317334720046152523092600530971814518276415096611240709558756459304)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [10884026937243897532080031589239174628882163750,2456276161389608552295063922784,233348511491934867213953127,1633520203991203492749241836497716188194925,28383230028441732570719446512841430797696662136402161612764264839494674558,259947093583189105867466879,24339961226686310358480019850045570,11062411117432883513980964807979188977793411212,270821817014423907130976397,1137489657329565032019237045592181382148080804557662353,20122418451814796624212279523322002,251482546468226288100485268,199392962369014254456686341409119447192,422945295665436447623941766794314107821180907271713342886088452268,70455412472758985807693058785398696204,6302331123711956884539983644621781458971981169563897604471,295006385127916516320356728,2069085621009077348776968584234575009327482,422945295591837739315747700909735712305229480458100514530918836609,2416686261896018120989047171458,51026389103863129441689478452845907701581530757582509737159054,28383216540236858863679875779621447620188617257778913550599591033270872463,232516855888818483943298800282499977054283251679061553226995112678429633718674,301051014153925465180252565,6302382007354300427098120563669446701896280492851907176854,307098446670588099741788568,3464741531808479576921132707872056373147388480646303490115683686459812,127826886297459211840336442265753527591304553341169460136779984673980826878063045978270120,575683852228118899328341025511949717789213007263090556225787488546364086155113255197201603693636595657215]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1212590757359709413718445809318374255732634037488235796253285480309232690965253506948099722161461540163819504571213067996446598944629077268918209673311929062227234243278988061033454857163250503984661578733922595412458869566180993133808887570029966955822808512615672876785160322357304861499329458658387810256279635414086864347828032983231501460983756852493543273962029667746602477516382377989216834805941107019424257785992875410454249813553553291008627421534540832250461649163866665812264945634265642973904755328646267599758311387549752722000396294186985980094133168676853787041195385975057329236001553010568927832211697749713359901120399832926879160682492861920408710277850906332357542902416469163348991157036459653509610185771973977195014309854450064454504315589513435647351763792861588904638735680387485803145326302397894525948715730106154898364078868479941298819922811530393508981976681348851344976824912990039298759527000327493657870038757992504289560128147375281421525988288245937641433543388086189595441344506696836864221981277810763887513069447648563361416461622550007041020037310994840805427868970890518392749396661119637892687367762148661283190813358403383210002391459770780151807759272191245175461838716928983580432006771977077836542596603862282736315148810057994443706077951798481716051483805717151334831587224945617755026839682358822877693279552798488843345042167283040751037773523196710998061531668539788144932084790297664921597844472407526233238797187674701772501236191305665788497736738198926971511639563003003966163976524241037086317910338189510297530122253123408073054346957463729250255876322458592844181341990555812347566380937325145739800793974915969044861306080020994091789781020695650272267585652337320242880788055299140486201195617275729664881559551745884631697006755881469719259020032558910966297377036078052722131773772984373098781737078463992382659814645065262765652495861458878580714650358917035853855447825357739404563638625749416828325454317631513472893758545337386730706778660300658757382053269848934928199592294859736032456818622587876345776188787595190359043730874755138128212901207440481295591147394746533494352602985713098379260788553856990732630339414405415824551185291316485200218044953023965189126401913599184228906693220155569555245276536020874857714602643838391135821086990161831701912060027323103165565344331291104033024750832019693707611016314083905013724349795235576810003814401032271317344051113407393121605691896032725630206012082495287099969794409258228270634336088576661563166002618820803435415192070801333286004332956582823809552502080437606346116509906882895374583034752214664625213530612241230922731399347796369550576695514752670676013973243033088262392106015994159792821185973313261069879076217464934904531487375307293123215716073444789695996739048299247499997259490049273148974506593344179434170865709527265391806662721908067981637538607635898221)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1383056425359871680457920214349379871255052,28383405266449564492553909361972704841677569570535124311700941998975789584,307090182313070274271422993,3464771154706989213742435327767588927346750448020777963263363206523411,3119763660248212966100201548308,24340010752750362258767647353645597,28383405286195619180429337243996048848031527116199397751106327584443902523,24795018356953785477693,28383405259865537590734716831359849590558587129241977493914892840992156222,16414981904565677483207019905462438765343058500,1034582028572699149884983191289121120463478,15416473547005324375427447540624061,6302292201365280800688471330750517895335352351092049881808,83085918475215905487503445102160292561,3464721778521565131367052822740184290889348950697351324098677327407827,579274655210505811475173079123263804744314279277749439596038367962,24340010752750362510993420037794532,686083032467129923242922346385419213613813,301050276302181319259106040,165507384944386073441750008495074454269,15659803059261144665185629627656960,1911609144309572045044108012311,51628990804592197048877691015589343727256762214988307735423785,165507384894864844945265952432606915372,10170087268306956663996255739391162323756133166,51628990804592197048845023908364933634764278252674857987124076,51628990816576145545612999743354676311282711339535995598449660,8578357879243272219035202298284938318275259461211959146757354592834883745175563635970877196512255]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 67564538620052013133545390701931935473874872321041714104793353300665296473949609534001712889834069394609157913276543201915796444485007496018493617310069995418124614090669143413487552581035673971289854703784658818127487894016722035054050722312637239227603094642862046290328968109506296757615381590481288924508478689007701224471137911283717658433555653577166888283116550652329085018160930351045776228669969702484724238958700639716069463717102649330860853120408728691298396190496182373975365294928757387661965512838733218659241218111038516886062594243344917604218967359944734105508225680619526086641620759786408904498335863824348273692204041319217480245604912552671563948945493147272149499510581285581255302764191288882672146481504830460376193482328752917651053408000008865889597638480802418336864021362935595777100811766595578806801190085431020682531259055574054401449763619911018376182441365771568619147123469515466157834202879941253414536291969700224010817518245832764750651037326462083043584073458667092456635863317599790823305310991775363208406030357081248955511532797578686047490126930773413262602470438745199000413200065239069956522332208939377090342998437061852978261399206383465806444002474798013984247410023075462843946812105473435845037017596598543419423051222627041781513501345852755754625903082824312598046073851613866486191000119053990733231208070664123580848214397454771614459184463920664397198398767251491581039419575455404109498504132869841381814992996218285773717042918083520757538881855956861663848649375141671301926007970994176039735553790910161772446790668878820433337350573198842190784401763813910813538587131587050264993579165869658646008841585549087728424991451295528395435897702662069804132404503223952882067975818231474400087890964428355670580129478203276228682787614295499351076401163930110536333017955642964142054817522438802746227042919582950861726382485810491120819354172064277997130173267569414567206825349172961720215704903524784716573932334298035381950169583175093927228591631089006339597068833013293356103117843225119100004885823901744736877515280237882724922892219692912731848292939152536984495429737749537455595970639699646752983166735424946843356184075182517007311225851917666979808239247294313602687674097604966374016184510091950902201923206095071393697784787649307279260126202955840344972759269915443094643957954933584645877062011304086456475375065580094446867514778563685935099371797482820930850570610600855134827501591708148531674230259946075326040334987883612152545361032006110954399957347435433853260072618312223864503782998378120153627735108848016353542697641774968917549952456162518952706164144083084768848582435818928130414453543489979546530477826899095926927896386335725091118456157983285405013191862842314120323170738729193202898173185302411309283564576720356388324893915662944952578608818217509062868344)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [275659882034625199570988093,11062389302142043096689572502043929827505253474,270824178756166681798421612,769322778486972753990291910458154884211006141885754507,307093723817714268094737548,1257898212318335824243342093453,24340525741858417895026015740538000,2080014525801965721247528984259043729517713,307104350853677382245067924,422939670229683243575347533369775950792420468051984627042603248789,3783299521305122776650426035358,24339961177118580614634365438307487,2080014525801965701908995551081076813114529,5442013464301227563433993512403014267075603626,5709682303027043301730011855023843929941486765,33831970415302090834243164547099826,696982702600533162112558927979952511003832,6302367047423585178791170637344779632031616695037232327927,23041778061239888141703923252997378,25256600349875724523869159084836288893505449722211126097992806265347885813434319154442,691534197289249229637114900060025834220814,217629670166245306378136867,6302340103178016645615489186232596932155669220178164886953,3464771149885929881678926003525854382875657064977710191613463198346669,304674101705382902470847919,6302340103178016645611501502245242184536957798997323853282,422945496140241408085053100374038105098671470669544134174261554672,1388516896968808365846971919086901710826995,51628377713584746363791437845195899409614303211000690086686206,22149352039888140210456694752849407]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 26089392391598640925567000811322908747967567302493676245139384072823591144555641869284565838955062768858581803648426236741772928123698925929812611707443131275876995151850190386185432681511460613380046284481825933037129345690960793514743278262553572400347404098866674232875917804271437236850711238705258421172272793468194397283116770329165745867287536917430386203408557747370468177358845374650968048197505919528484393023163337638299791713121736352441259336337576229759115109031368576181881735112049238620505869776971529325830283537461234961675052172253853012329497437127073628024791129301173034359701298775008489807612304345802426933831435081937122868655181686030361010229213934778410684536554299630267380173558957117580581766620976026332563452032509371363211210548920849495383973087005491974482246078117885709781648751772952165902271140562559154747510816890440185184386846514553712441972357985808789157745232217105024131823613837100479541297468225092934468452922761780879448563864173852652183641818759265418971150952463582975156725390850002438791999488136238922992515862329988739150524456123350171635455926485293118220095089896218256064396160005680001470977490863596507659065013553221406442514017243438068121709336847690655721489233089384909873160630728268294841173403517781752162008724774440160401992051412691000228456998308566360463047008911202656350549344479433878875303113288969573869394803874293281654978550089380364031520434703601954019704636640760313224153278147383999780059393105814934028218715927534943306083133617849703486313773505306405728039781669165012738627559127876495697682283731388535582741972383247543157204934407134145618071635220211784120352772673939682967124107407455040294818125750885750476954116988577226073930551392106800816866366184594408824590654804899698380010033519941916765457540058037906517045465120568776555779193257128051355471585475942846773813268940216119225051528504469700947405863883080922724571914048958250605044680379442553524043911901405711489374656435484218592886415902364976775101132178332466997222294885342065881756301276852070679259110857062707494198520442014099213317260710851796034763666612893438495426102089487525240352165037662822279485812184097834165926783297532677563864652317238586110475187304354587374318132040095104166828612784637153930780330887965364111085483366038108594862434576703311120158427016774005778080769541043338631951066162177718136729124828809674062106468199915127877777928842132180418195266931065323528522573659712941044243792277052449683828598125114837344839085805268813985184038896709680111077557192565836623390552953585863282565167521866370081626953511825324403647313986410980027181148330022454813820565887681181577801367703724944763316509487837008913126783934374218447480095608209782893175064695532917251878255502449073277640729523345779652941746942271887776554142970825338899961514063568077675049277749)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93911471983273041258580555474077124676043817791085,51628377713584380319256290694552728365794732649380652912225902,37634672962157171814000,61149518437970387446862592061469240945,19797741476890780271250157168897650,20447154954256502023191889649479284,4558181610442862198,199392961962955412395102782254962552439,25475964284228668315058909844975224,1531978879875403527072324495745892319196555480744174162684489170998529603866856826667725434490,252573928345834637301749856926650248827,10421538441719040612388050029858603770456521618486660836993,699378208901155592199980883337446942212103155411737222302963510918,37488324078818039475848,304685908126004227818008201,3723878398533872699523302993546,2981110748332759654290761330315,422942884865952415223119786589350656687835387580595668764010655372,10142324016896008946254645647945368,1241498961694435802218873278204729519156892,37191446432922193014430,299846662424145421335572128,10304702164991035066639934303809185,24339961226686310160317237124542114,24340010744287881575528233358896804,29856974723799011120373950611500709,167502525319324692124102191981284437674,297423793991242609478184619,3723878398533656513543022620332,3723878398533818643129607958192,31731822944967077965490,379619974628471217819823795,83086567541974538243880703814135230148,375220038533202011791762979948804261520500444358168809981280169857,6302385000508315450953801585425151025285735089776413290453,1904778991159338946797338582238815659557031517634510358520849267883808686666592255]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 43036633286233503064066338040669747898201590939696261704426561047283203781463319917946668163254244240312114645612209689287532569606539849208285103660256524177077649124070344953177057591494676878307642204732265481861375045185125912284108705282453708748661888483103824985405084779000656370915994849068275333178002760426367557761930072704306771055301678172836187499863581442922702066528113000380322417768292036792415865963415923504200910475237468137232503446741795741672003193157486833640259402078648168641105381619858446356329359283985530568268750702583201532314550502530874633899181406566776400434459154378300150000593067764961040050311029891545354839063656268509272860247689290869241501032895049108860494994840158957337854596041052698768098645292206132541650332506927151777735904607194744661058915366053200525031623173257382722465009846592459745894686609403278365564043853421750717492107127899039709919685252277942815946241427444069161815169133660003293571743064922101422753091193864402038174263585883790064753993641800205904011079135817099210256467672359937736595847915382198776016202467635824203251884897640754947984729314301912765511153037583970321797822485543896863311317065900051960189549979375294041608138318411829607410509987376686551267932587963255307225203059049280865561682196916028585323662305300278906136803244305605259210925115703226924139485958894720797576863021427561776482306794502582700830381532047496639879343816792439526335312362062887901009577873578958434693180457354661328172430504180027288543743286726862556541545998699343843238865220091381852789550008308740844197167477033710080678628972453258509933338984607611485332053137068832584771052508486720707173408657630161144260623261952039454473193530649421900351029404445654111670013895742672892972169591303757496823657636629928522192715596124696411694497856672582402719239397018991677003856263819239631823501156444798061972355273955537967020419760482494041817527909027722998922881585227192061758972783212845538648093601192246280554914809085640577588999258525112141199591023533888850984277219331438831797249925258269673938453654433142916242311253037470830370280106416702584946805352463431767968827767690094918746057205556690165197964519808787869190142790760245006320072901477275381656638956890173309932399291610443321306939937910232517695421353497540793111481500777986824314939695628779476070267062144543307066404572545384484973751064626616379264810918901259790997922812492808242259979295684869835778260275164860458832608804691812267483173023666711603479128761741946044922928465805869970871453353021183748029286881172759693297669285837193566281594286747011311548285333348923729632244629992448207592869509704641757825808289389298295203490126878912189595120424763872681006744453064288076248084714031847504427060673828115511295059223403176114129859596978579081555917927898083969187402536834250773704377331253546976504)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5709671415984738177134914958935709228513505296,769334106507362725946508982595843630295630394686877914,85080734143383199721626390246577942748,24339961177120203982164851285930205,10385831803403870842890248682516705,3464762926782664348875485878502512624972814084116403981792537103216870,19797969280834093634738913020621031,1434214584138876142055733960044620217889484179787151762398124905948988954250395807384022593771,3525789855851890149130914541805,29856974723799454148540266781782255,11240904201946077245576854656297719891614707953,83086567542020479491331627350391304434,85080734143412216007620714575462936819,299844891680778949317243124,23285474029140240721545706242748665,24340010751541436493220407258001659,2971186667128732985183248462077,203122856559757607685796094,308304569089632041884659967,422939670401352683745100007522982586317206283400268239310262022409,279289906697023172663292171,3723878399419406447471489757452,2495990595001978371718526415118,3119683857122899386158574678287,259947536305046874896707856,279290349400862145136537874,276872497725597485986132245,1355848463355920025909220346250006740283671,85080734143412216007620734373381943579,696981373615817339209791294231160549945630,696981373615926283982157780998709385900327,3723869934872201469844639756584,51628990840523947605384738379512884394686678664856548005818665,3464748112821882206463538875459152855604876733578783611716458480316714,19960000754931576289883107172823342,85080734143383199721572292067951685935,379621450331966111025312051,680636520592132038016979820284234238832949,28383000809650068019347317095354144962131864063468355544006041397227860283,236623192436021264718125644604373086526,3109858921119466405711731143054,276871021986040802896425361,10304702164991034832428563350663600,769322778486972753990048174905184985304499229693293051,51629137924164120397253667663076523161207389623060828173808125,5709671415985387303427114018548181077094183423]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 92846185271590107037807505556720667917169430792091006238559147957069266932903939965451268670570619666993613740951648725281117320185820750056289122791206977857347238417683622930317620722344793281855166207901003099081839836222008934969772410868321097348769340205838549244763809937581245007232296190318105325228270418600667751575934459462680307730389493154212752599789392657211539959372001695464023308299435507282679971824943520528238906958829798495770104083887503222005077948582599405200734606036166645300885800352329547966509187725163512291907601971987777207477990887770117348064729381653939427586066655657706571074708823348995834942298484111713349465217692471852656820187750172921257546001447279177047188851428270925238712900421221743100571036784653938221518882958743376752383165134852600669483063861659145734112808170451172523103913854127775777433451164623243001482021570672264257151826191104065426977582346951021903910295485977478626145332338530926691640776632251409199221156927418674423381047590168759152569951965200913971071406094972399379523699196265179253270916256416174371827383546745778321448174915278297437312306772084043581993171274660195133034703777438292139829252737192768686304650920553216105428261275599760256748016336894026607279756097177379305196097379026545656566226146959861073145637400722934260678357608912731433204123566306970277667990061907730904079618277992188547267705787041979200280764958143713601145591243418146371662129244475662409383116893622808155990955898787266224919712194637427841284560093255809433041076474436422943776853257196353595581160609693818781781226178035953679706781702869518791506111004285298160480758131902235561404368547173358487038229344420010712347189255388368745623780107004398436997520923165435170936122820198234527521894515668283715932769771798481252102815332077033792120582688751412076287218566411431497488714719520478386182792831784806069741692263666419636796826198231336027739303592899188088004636808655090545934147188323131608515904915664495341285377477792521748466903818495620539080741940480138615246782034067693753148284300031240626996905253860294863046599675580301987675909290909383630850571360250766099641438803919810474801284425783550022448302353661985121768494320657682113531276801726644275526360473692584199791214234705063982451340927310808339015220717392824196673274581612668259155818514755891495650816945035313164749749755074703750897288189232172905639513425976075899178284731806249107446678364477222407748316698972244807576795110898848754329782384042656859846205964648569278037648722057279281820523425092135972633360947877856781459571427161990948655177306474611278990854579411771997383408414392023410712959201032691316516504355978860785053070433234233026656689793323530910305193521979328405751577228278809781425545309986736143964326059280023791214662293077746700596449288444150481591500595343352460212167227219794631824647193766487229409928067133394761660091131204838756356242894597745982438903466035504)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [83086567542028948170751430060726694401,696981374102832873534429055931778861937154,696981374102783361977044017006524458643973,459410260233473144847774299,11463802732333134919256688589032582098798752348,80808817323,275659882268902548737274601,34535655960183509005034,304677201370999989695066859,167502525477800362327216208232658154221,9637101283743196114111276154816755886038268778838474502899,9931340427589446774916078784029615249293066690297726120692,10029420142204863661851012993767235037044665994117476659957,9735180998358613001046210364554375673789868082658225042166,37192960029468032152311,23193218697644521675993414187909756547187727931013216868043656593198631725012672754428,1188376586713697876104273726141891561741940453275742973,34977837320018503054078,2495990595001978371716375032576,165507384944386073441750008493996684033,165507384894864844945265943636241462018,19797741476888418943878138688877315,11240904201946077245576854656297662713785922309,1355848463355920025909220346241205811983110,36602159508052907963144,2047279631194966055083777825391944638706443,422940876193424029883499287385863344261201868602415991345991037709,1709747439026171532406990828078286173451023,2466273990020272877568820818704,24339485793635942417332294083851026,3109777922941762106782305301307,28383405259861319255747940894704102774622248786617006388055460203952780151,5442040692207817740204392500713620205674476457,6302382007352962197264624536252298845557986893704426075093,295009336624980509334483928,1904778086643813575990997152037997470361539628565024798330992229586293251496129498,422939670229683243575079690283877419668656460166916989140756214747,3464721778521565131367052822827304552189083906839212376223197861917660,10004900213551009440117279441332882078935010429010514981853,9612581355089341892377542602382402927928613213731512824798,9735180998358613001046210364554427662618112343506200998879,9539021569127779227176341945079188087114913735866699920352,9931340427589446774916078784029667238121310951145702077409,10004900213551009440117279441332886915228656755479957386210,9710661069704758779312476812120027551973858844020705768419,9637101283743196114111276154816812711160159366155892863972,78947133716424262566799574261232954734786827560222027940803557,422939670229683243575079690286536200218394031596583555214109455334,422939670229683243575079690286536200050025722739818697917150442471,38874100146902976815963912069791493640576721121501606379374968722512950249,422939670229683243575079690286537173912736935816117396355289625578,43733697987831425037317619439835585635281051724345810157990521917997495275,3464721778521565131367052822805523820870879089192226098603057377227756,3464721778521565131367053179677349323795464050333716524366946535355374,51628377713584380319223595005680381465075898880439938449847279,22828264234593563185219831701306884276815585505130502025551932617114376507739866575857,51628377713584380319223595004382475618751048738184400119935986,152215023827184312238058231641702216691,1904778086533641753934279378640342492762131187969959503254725170148401450656904187,249913362429097902845120813522861437949,24015492190628864552934718364136447]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 71757693382081097527860534427305702136234702885979437464446327286297633148152314452686634057668820047584754384889436296398050540181084258694031857438935792699736221909238983880301712366909480954686952012508180433299127035409782883622633144709356807710817268043581926188469000425769201547213327096520935467983647339532225567279957423088304140074890841187245807260498089840448178580003143297259307830242965553616885932521233960130972256569436881997629775723965430633412902066544454406747927746348155802407684152920160401771804319177088381226254008729315364344966424989500961855088990059060910568259759944031132061124595334838033139368856197395490178749721433539653480624174553392482974030693514457754692262863077788431627209805143370567362059191039811922631830051159567194192485719193496300365196821183102172722526778669801708478754039365431177846504524320803650765243301834583811436075177918212787564647858140657533276979871556582057840038699728272611779614980851619105798958147809828112335924103940710997092700175758182010496965279249658062143862056652976233889165654607750814978493037889991406623780186085635712429617410788719427966522516354815245430374885672295335534225515821917203729449009812489278983548030302045490989492958017971031198550086489547528689751294783910198402907542802958761763493700809147203870047404807751478610689370519250823202609403651793325532053236454270886273607078419795654338988272145030219790556589181173188894054689520281199696535989369091518286556178110485348059633124766028100148727407430657863113337015078515202556298506773636781745886128878762328527982797991062690186185771769791222758533636823928695397896923569407534108020263710091539258765884000981597630298176801124096093427867410222088973249173313037368149152964482634733092862552361625453160537703664806010671655704325443635018394054617163380793195265421270824006917914000731157562740046186433883989543646664184339700153406560966207202503335689305356278668774891234172257393501649837509321498768744257568700166314920057716483327317780066078719438412905728475935002218175100985462785891333125142573010005442332811541261781919278834168427304773712428747778876617830295990485442425302324319786357437953942603716431753797959865018982314733665053366672180139070274245082181034675239155197438947684812114696971896218542477028871884799466327456657910927444782860999833868167746321589923768779715302368843875392880638448757794485034451818305134927169061074985183103166460378649688875318355322704372314534184289912153454816922542697277182649708671679574380342030563303617296040901195856626856036349358715404424930708011996229265431203625351119329896760722843594443777919193911743636631626045826141251832282516966691790194677188625442086475684425222803148600769727840690693846804218711067264482401980893669646882014195598398125506777553099657247635858770151564021620347484357235828835189898017528291124811288867522317497385009588542096462632267109901491264040791772999495936317192908759382390637469732963060204131229995619747219250798910386075685791444750791823833026419172395422504027557791312639354985480474202250691292)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [487120977344790572858190117994114012294202048596499938198903010304,2495977296375096620244014642177,24015492190628864552934718363153410,696982702843813119293798148591810379396099,6302382007352962197264624536252266202641423122136361088010,28383000809649867127565869756830512678740451931292200989138894558854558794,297424236713100378507424843,232516303749107449688909517603059043474075788682480896421926996461376442381394,3109777922941762106782305399891,1904750941246601916154296106017195113317092823729965495486173628164732968103818346,162184314865784846490311425783475123310,1185383431360444186927792579604495993499879324675126384,3109834742898240070094595470450,769322779334455526683103075122057900053397746784580853,83085188219282875150287780710198850806,245252951054120384636087392799660193016,3464721778521565131367052822805529804830947361084725263713952352843001,232513542632641835468127370462133146386935292826555885501836457405509521683746,6302376021042255689885606959991045767527160273379345610087,680645826161727554313344698854611398047080,23042055367062242984571076682069353,24340129601038763005572956227253610,310730685590804238764619115,225989368430236660834708083067734242680,307100217558019175858746746,15603942082167065751329826418244050327610464759664505145331423577808062992337408538068,15603942082167065751333121043189974674194266620133203934217254638187356711653217187327]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 13000288350653752152185844010688936716995867201392668370185964870031678278716997994242569180117439877626101991218772886907462869731900003994733613226265725243674030413322074800128710838963698215648575102229243088951482100824261910044914489267986783483647496864654209026236995902432197112056657158920706533580298870026058140893374293093267231690839391078365545807894127660892522094127624645642000031168536556853800851994620099845717734984774819404829778921528642984595035369133490240547817070478171929224149017532317365856969701876897930355551739312497821881928837936725229235432884162782675207011623585376807412796120706843078421409403070005263419259751244651943263093886306852497177553643061238768259290548374470704152858848110757893723492260952521080583081465442455270623766959330995104347481288965834975151973597052135685053786389552229033897245055339173011816662119703809805926129387712961803821705804273519976083262790117406532484479337646867255184623812403383126325935369758071597344983151704478596673508478534035617599610814702639817951649736677682866967038552803684570672934493164436926433225091330787595465913762546360092642418011706445391148262457707554043139758882339903644681573565555078932133520153607266531709871665907027448842647656005036826283115946219367171056532531645515161310290736412780893129704517257995998240836865023560902137856377225930919666839877595491508101277774726742669873258818807979894518814737492529973919956835227596085374910384471799006264224232916521120960687550251956447875681482409515940921547773935457096841356725935384776282152032271590163756441100197466838788573272160204358199726935984878801081602974561025508705655438490883793315309688015883987968351679438540359915542354429932099173722107718244786536702165739908366617578400033979689119876221483902097014787740643398904602904157611450540211444236079669024308388907706711289825617628068140500179789614913415385938022204412322193995847915964846159122390072607781181439658032125753842208284341122037652850465185770351089062791137684482204035360474912063278419183275664357596387169870385695669146649924068316509007408881737372823683963607207533722865363695058381298541754940568446467142511991153772330661756701594419186971784267477027554651314063026498722555053276192192924096209006846369424591503460601609186637540223999392949780104190291804023633443166203359557181707539977268503253291815856283435599124124254584776928421468694111399837003175623368799789210882339106951611766684999582394288180616852995639581777293333725325086095031267119316177550303477330673905883001432691595580720685214299128590424598232885736809758598695145742299670716980292220032982769821834347681975973892946962759364862918520312894370003858967839358538813110816672561963307787270156447107801912537179265200124230623904323178581606372684094700258910001877722881616022820515662522225546637131692468)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [422945697620587954486726034053546263447100264433638361744295769621,75110144357079076757814538012160079516,6302382017950454944801174183268968071326915572952913589919,51629113491048298648063897822901825735726601002637115649734315,422939670229683243575079690275899860995622437973589168997821494956,77103905656923706592079835640368346799,6302382007352962197255983580426895246907976137276269180593,5040556491922684325423984145753546039837111987,422939670229683243575079690286535064235087918246274961271540561589,218839925862992428948928182,24339891873029890508270741239019193,19797889998264751588655474400474810,28383135660399669823108050056698929139612906056123977409052158875628123838,318456628403429186076376367675731915903604499427341155833062284930937650984640,6302310171625420832587507662440739325005905851790082356945,6302310171625420832587507662440739322939870515534612575954,6302310171625420832587507662440747788814808727501393016531,6302310171625420832587507662440739325596201662148788008661,51628524925955447460556862770714536556493009835937500427466454,34683752310534458980056,34093276356190658508505,30256281531265033844442,34093528557769791256283,32322316867520503625436,36749337333016076433117,36749391376205698676446,36749301304219056387807,31879811257309774591712,34093060229597429741281,302267762221753456221337314,454573966659204268369426147,301058836402119036642309860,280504588657459513487668965,379611415068972046080718566,2416692306967874087298039133927,6302292201365503889822847179575918138100144037666814867176,20122418436098318013163932569188073,6302292201365280871477838447887117202470718695054331262698,422944692867471506233032902186326842416863652691609278177288304363,2337507670063300966395765470956,422942081519589792104630452058064977982483289168186121643818923757,30831778362528642248748757804824302,20203538195173783657722684865165039,22068380863841420268078161786582768,233961328246998281195120574452382578417,84415876746694950045612314105944192754,253908023169185268706937721962045552371,664311607286418147382338440656557207500532,175075022477890154059537836919509303941587424290423799120864856683226190704394018650633973,127827189958059198924084704595577231129002184713202790959733857489295881010228070377240310,153552027870888401300797176,51628377713584380319223604976432347826323172137780564483159840,422945697007559800009634521914777065187773503056504022131732297505,3464738239794881600132614850261862638949359614541065669373030506608421,6302292201365280800690465416162846464154692063981144029048,10304662521891426229021343541245822,51629088884306812465699287747422785865327445040037092425906092,5174360963117194438887455758878790776087787440,500936855043853420011245967674161800820657,422945897874752472467157302763668063133596637122948667142558889909,6302292201365280800690465172674879089425536130684426827709,422941880529641827549230199330464732711856600556413610196332885951,15603719710692162897135993700394758705877486081183711990265796390779365570419840563138,41966082549763485898627283963054111242284825420649460252992733262183315396,28383405299359655638998985580923548311591919441088727234168436197483263987,232516966694232203858280493615194842120072077400758683268851148927539281704959]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 11690421318764286196740389474583408985054813837866934035825135097857878836292903544962340605952215713462137416034755668674431185469598351746366746360151623836642248826547359130028101832171782522046995713089775919648933161624462967167332996795188843376697283004609906173889273443444191167078075312210945187665859932538801088901817240920043432381682404928332873188365420092701907491658292035790733117864805503270765586133139850679525402480757095077701681026961092471910107382492866534263357167754292691140960921222199726710701998457887087298509219042304358272638511717270958006764882029046379638758118003834475826647560551546280534475941286860163283848328386673150526383351326462901715325769071238066768620944248612230800627658268686055691101787197227140343611511572868478451107926485351691841310339538401809083333816547087198658737510875871731556528890692474841087978117461789599901690153806442728550104022052273424660274441832563138730387505712881827575436340535393108508706307575666273948777337115545148263998916096372612970862057768627681439025497319682339496337163555052478204929179879794861527119839204664789229899181473504122313926799911617222908619708865177727926098107252975535495419950894059439660943726436495312681332931438142066569029508182939257703781001397458476039264371863856045792549953697839014416711240308124286926150219933467449071791080309119860149236127216727410018555738867139537964870618160548682598925851401495634459174214805506770084025779107961936154218739737605524080970932299941952617259432095796801249237107201020384983169861741343961105580460377088945868308941951481741350461985415375161784759190875112517920516620265487348350620434537630179548813805743004971138476764985052282395982677328813132534345520457100073478823079474899527345466534922547828333747337082336374045787253641672789561908325259183871720972989213017104834973467828960250054516024869742061864101252946840021069856038629992833122676125040752640414558637964544355665698602335455934670535500167368555054049283146299637853903275011346440392023495911919882596046801870880637639232519300828396950125092976127490752531239219067160212291103828200507835381796356121150857388614687777162697770796591823920444614136009155187251955856680611822906642181754432361875447074299352312199954450116401261017232126886385300855218873325811486804190139485638536482225560675280585417080178041120184157350417359737146435192866822981875974358139038777765179739489976109865516184115447999626248192575111149586931861431553438374730820232951026864949335979167709633174481429420938511855242566932880819133087423409931475544177006361124298592833607169185896940136325945665545094197965815935393431857295466824950895355936737153328409100923667051422106665394324542559688344248800037226846830332166113496113586978552206293287245777986304035636049966524840954373123469169503502148556360291098589201473587199861062593097068085460091787920989535139957468086798472665458126694432561062208689829632082454805437398016150785638455782613221479917490717954879901481518847620875855279577627706970153)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2129490217410944005755097626836,6302367041576195928810101661769170928410607109463168432367,6302292201365280800690465172744220659391797850016549615924,10304662544862787635142154567596342,128285918037106216363040850162427181391,769322778486972753990535299398788951345881842980403537,30831758495045854556423833685244243,3464721778521565131367052822805523822899357763061812260211428725766485,3783299521305122719464814524759,36749337333016071747928,2149315394435435356638494996825,769333375756544060494968681775857009002999563165284718,232513542632641835468127370462133369394387278132787300859019183889124581489007,2794064042660597816536933984429864939802160879647867048538650296501575783042300277,2015941202985832971768991760713207033586425109265142569966088245392732800212547962,3680455664557866295717898180980234033312658382803814365976365304953235,232516856104514512325979050990027315330254949880153854689206185327747067722209,51629088884306812599585438670693196445769406931175127526062591]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 4321595522408675291529793429320195659971088030186735773111610594364334658352960564644814958547536265411321815651952048189456244508719284702918136171792401603578923824804219544255500959964186061303713061624317351385512152382643216089861960421775981964762841777198303249301171922345230085727908193308092998786832278737196416277750327763506566228861984772226306105824722707063655963020765666275775366458115162706787584404214156997926066873273194995792247997423329745261709471108396503335791548454167311827202535678188319831666536936230601597998780705172866613208258589834311042758619048503606768111675538006565640175744264973773349864756508735480217394675900290560930263657370310816205892835175583467188835599445571179920313106132456919780768486411502364669472570776968082449757367108125373868532541358005097245608507285973395141215230480291286956717895641865408389415269740317955303268027066443549373092872138100112220807054682067652714880544563695530569529952357652589768441018499202757414486010502853833215410648270862577875869222571593529922521483364756916222741234938481042168893901255355331808583571196552777253743695623252847929543558607565245920998008433754519481858279545525705304541607360357739145711572345909682423131539361934482207429537538528332667391185783773755529279147281444076241882563511916998637127469240689138112234753914347453248724537311004065260715717092606059902582808034406761141451541195219723396771939288947800274255584402582187850192418909393000991549379652900683991798593237512691103878462349933007140274668818726334467178085387994524246559884747835338616430934523000966341630547277797874925931372220072262024158645499312751169204696842283090094321744458091119659591300043890192879896422936949710187086041274725009570634328897278978005924224874154596570903573260120867286804450086815389848992146583469131451499417449064113235969461505787545532557862775021747490616889853298223814915948810025189710310455523193734514488366318786604602539087270166758411578351987007256437937387956435458806176834415051586165841906289677319818293676283631964801229775351461634326935398062501926298085178582915545758435422438437911004336893717285354862368956867651440913768128805573349431502513138936917744264035978318585142868838358692828170444405522210481580547183229436963807220504315993851046815042770642735074460270168061691751393491208589411613033185214680117204678315918965116947212487033950307271103273712478930927250927638104672623124098370189453105396640298172061257100268253185883783807883252589447214900995289186127506092780857240628413569076048590947973131187756206154491929764777261355329900059530001821487080954074824826952676587233967503063807600466171556851755694841392691352167876649022285297098315804321245330170617553370544518052921693420153035060258406685620902532542529863878203883238588422985105956)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93912765595281257384639731662091920044311470062174,93912765595281257384639731662091920044311470062175,422945898463323551629452823161408677724181899221810889622512122464,3464764572287148110294470344540382849099348702687379797559339558287969,85080734004733910303086432145050843747,422945295273042748951359090928294153049367828775877109394961775216,2456343868614204546025544923767,33059375942923203689084,252573928385564775880719306025218259581,19311171596153290128352622249687682,3464741531808479645772110002393891397718505795701446399570672562387590,280504588423245939216595592,4246614545773233264600147669197230424786267948671342925729659341945501,769324972122243753977967243950285561521901693216144032,422944290936789039633574056325959515170802756826609750779756985012,430394269459054414750071482,6302307178469130855035212507677999084424865785432015026876,3464730012271972331599584007366603313881803287788648647243663658105533,51628500406026427918660917024068570446291669668207879569980095,769331915280909800077944726118038144345258771084655297,3763488851832612072969928620738,2831117511216538987550931495219274909483274519234993195435585516329547105027144388,93912497986343528126473375146037477673172009925318,769333741131953393219724558157578361908459742992022216,24339961197672090489566136931367625,23041778044314926414897535674628811,422945697571548090601814191349520807054519949942116400642434808664,232516855888783926338554655801450119664580159484874886805155503832877396441960,422939670793731407506486498464817364400727159937775178317408156521,217631442134659054547123050,51628990822562457322724944297076843170806264874186793589062507,6302292209038922758141360170525836062549737945446594558861,2047290265018932327156763362224502903454608,6302379015660493281555168862094305818389412677255565851566,310722420152268574587370418,51629137924164120174213537934774685204994800737246936373672917,1047160340136420957586101900046968677408794877367412482883124588964049598058079558672156376024,70273907758988572431847445191759540095295691742257670044476019290604576986496756903699371534062468068,1904777178815220759679774807858573428171399401023258090153084884296718323343440895]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 117340280737574290901501237932664317064660243040008620199815307612204019469488590996290459427447202554454256575288862411553102679162849436795340827926419034922329670710513436761324133512298399742448630760220057443118701157972433107892275853024109486105440245479817267903409623250247673346100052630262092171448763964939079168954014308784449783109983970192723753823806560750007719250301699386958968817323926641917118019613462762639209165059672780900371738530202269524484144828144355166327975672041632102988894706775560055687748661166859986815281893199248702980078900605543042512467775355901119386954295042216728585199859171554409375937833529243821991401391675468322320985506182491253454873935071906184193419845420222111748721125396411139166432325884574168479141087809220362162042675929618882292649233947946734818750117631538661658337200003691119800037147981897475252829688552668815178852264312041162421138729376547432859301191437461958813572343106866834720580667836550760864277295500698669426542091001032793170366907749509052267058857208432920717952229942341670831041866360226265191666897152312513867435896301687305207090213653253365123390642586826885330330854687632188661672560205000178481392480630203113849336233987642940731157199144715800588973535940041555568879904588733703103276236655243799265146613807195338617257887775593733819708476884553799411781799244985160805169144151658026418236786800070967859388952877565397052244161799190691086236735504636862959608799030416907920257661994127428262775905451880498195144505712462915105557163261147270614472585701412251687125824427636463490094935818703654807249824134860732817868492935315650323633509638901842625936186861636659847878314631831226816285823184795441533561537209176629659575769265600816358625730354878567918392527642382039747371770222112202642028675677966318471637826109799372618175499890141860607114976053689503567207460983479960153965582901444157594692480697248964605094883736248246590590869253605630821306520323271342818175301102488170854291117652097021038135556557896187795091467562398727618937878475598161194689204396931694105071923843857670111534375383666749407467820862541272194014385401169127981976218666815656847505588724140372233139818321142197454117565698315425404000927724677108235281836024615464597435968750808294411812848079006167289172174562260097184880614485784659052638418273609000323011964769707621801684662431552046338209686344277655802857487512261832340116829147212785198636728120859013502199154314206557798462158387516313734885982565986152110648812874853701169126240289548321610012090153549884335302202031356669793292024214717092505947689413697622092998113944668241113312218625618131629201558623994255516179909693523251771464601614171193421009413566114109275183176140940321185207719863823274228425514708060019842328163330563048757660198481048118900144415547399356753484886576434216072575645264941263772297769210364959198828279768731386421821915982989374)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [769322778486972753990291910490795881340590132606811229,10304583293725074771731227631074477,3109815400085126236027799714990,769333375756544060493995007267802254147685187551247535,51628377713584380319223595004382406294108848756889005769276593,3644650234838872595242509941939,6302367043769831216152282687891370624436639031930100563125,10304662541230402149902887970323638,3464757985849471332986330659751028946249140180456099531396875843714231,109983440222614745822390717655264874065014176005307,696981374102783342633197795423546388790460,253228319048638126180440218127293562049,3464762923367724812463883913773202685290145536510446752506364128836807,12750219768556891014001015554103748680812216985024591700539556190383481326261261065018449729305804,4209129131350365186308995202254,232516303816527062411645617053870542485878445025551972720599093946858608180510,135287524023172658829161107489233732574580595847345482414647934100531101686793265960205599,116206273103828608517014591802131415799758118203088537841890298562058712145587441627257425212604857697,769322778486972753990291910460574507710448393910664549,25557103902333738253865460967062893,5716025433495312208751024178011441850349640834869976900139798263938441,6302292201365280866028667548970360806495157062449432542606,2371693403672386451756419323641934367903999687662177453867405878569680061829332382,28383000809648661556167891902695796290145997938244242108573282533590056354,6302292201365280871473185419705377430834051646267872525732,3464721778521565131367052822805530469445083929426971736833434071874984,11240882419886423064890860234661838777025314219,4233134566412880131006296582390968635934452050948375722663043801169372,2113023438920781302347594075736281456544308802151817377148151380204079051023845483589181449320905361780427496244112390404059070807551]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 180666895479311090256404374384141237664090663874103864830014018731653191291630026361397490403601534159705231699886035032315943969079475296772136540611500346923750648811879059754974684921839102875102893310665846604815098532223665490104350330938606842731262797914403679795410547611379924282744134541591385158908009416117972165580482748814967306354996168011031456018614398754637613847935648548137723804180426339989771078437301558359898746651643863872370403077605682293567329481041377218822503573571744658933505840236179798884330249112631817480007940736017669443631380670827593479407156061409418353045802274740710294256472120446510345209380055978752135544037491612616134777498095542942232467808544616911446776762381901331553904583820881531156588683129118486226419594931722142301676255030205949594613503542172030210493111483222289334441915052995243173421576724076077656175080694569672731049499671933159448572526393501838591221868822916858032917344257970142799736797631628229765082301651337586979220993061886419971465184731216431170163735631123310728602560260646000326057406803182670727400990638382569994634162054912326986364325038786663596335395576834376036794457840138170487818922134747713722174374458927010564634886080561777158479926277224734352366628271972260980811514451680586636886971190066161790670568701081161798306269036712405966035631104647217735212180419205601439109554916533491664359050353793811781388504091400288151319586724013905088415181922122643931721529489465790248531210474224173052085913004824430539195536329094889919216941119953998808831529701841283865089761737030169160282454442377646963087645456423328672591910860777309317513315263786713157510372481897818327445313522930217849520932108183047944722285659537390492978588957991485255999336769500539885030955993426760774167482002807779257669020454426715062489008647107216707588646141277368555446417376807311693183387641362513003521893059234016747444365413471107409254768645270628282261459339351372881361656092296187548404195986484833685924892880049142825684302318619093032899151915047688687786032510540018411320083235381547883786001546722452684109594288237097201238694822166267720227270157616393630194461361006029370173632114826160204340105548155955237202372292839647316015150717800823437642367255309600415608425847971026421105980025104016285169740700082286068724728124846303108402051295716582690261839687751268160552566152247859643672315368951768368560670044771654028074913340015792106730506340792629380062241643507562100803841225074303748854922574540788076476976979921206252473136490613286752787998201793061915694134198876290310881279761590636536166096583192540107786343120831269884674249428611245263606383262728942535122491936771008205720829244248311052893967546911289669465760613276337084743759096365929960700806538025407957964703542642930945907637909093450571799051149723983281946752225270958064)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [6302292201365280800688471330502929887479140991638726688541,6302292201365280800688471330502929887479104962841707724662,6302367044866180489714734891918549971990985716175289630584,6302367041576195928810101418380233922892791290643273400227,25680894418056071528357,769334106507362725946022135426200333736030445568802739,15603942081262439771037774486442579438751569136153083280318417289945057375499933106126,3464772800211546534948477215078824451537337374797211753867045024219135]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 792028592515329021838786404335653399507023714357862590709386309312435936399396731560764007383102945142464357817129526583825865635804423742674413329453013008055353899475132642732940503130296929855626237169429124430329317533604894490527368788109828156797625263787969725116659418856690309295759842758267709245374056353698869705379750406838605562138509965557757518960465247608750224749978138882336903084808452043848378218046420664017325171489370079879945346349895964643457203101312106425136022456221288067980866273123115784940610304982416749439607495976248630097559364571874761029194207963492933800193942983983284811457265308565459578986610315759272097043752008311969100928273616168987647754973730713086169229362503626581160579996236387199935701811809715443933491478708568761813826795878767047814393655027798632350851986656784700568191195623550575523446806001369955804678319073780381320061716787288719585570198564620583884184579479897543337727367787502865419872662526753560658413971590071320012654598342685556420261141949906450727259272194131407912959279871136715389731295424503271847805173437529020272651114257341845480488413545438339809867250377855446760846242443059323811630906161109966257976731142092000123088769493034982706979083084243554445568927360150651749107670542823637892963582269890904539885782847834578378943726797517703077927243820173033727064228207816564947956953583195904476712829711484086263345588198210905202819890577790766033290642983890523741516455854487387471913039527659326725445270417479031168926554636047382840736714650084494390194965906601066282067048737233044579448103094046094019082501703831147947990202640080645749597076434132542043723394034511821100961610349883513378761374424591793383761319033417989281484435227385775040848232307958042838934904335567566362288458214702990720049802785430545784235790516276745926193591572317958405387400235372164860736100910649315292262087407709289310361365367499005820676250933998546604615194955440287065195437044745284734995491177191276311390487419874136812322834351440087717719474075521409859271949561930400744118526888024669874309864654773530468455189567514123178275522100131229146410258125617344956297725008217351939485630130324874810092764233424780512389974772075330804592762052879083891786767300011982860403086793197216787948238094937892001097831952608783943568382515350031230397440861405391364096284703640589903501821676359194383046168304038331649884912777750290739339104278041078296640062964700413053761789988636648720556006480354232814141847774503528840633336751504032221673408610917575400788786887623973179912109782608186118677961445952681496201331107652386769482315729226977152047387716851935286931810515538241552971023778464357750465253765029836086490823520699392465170307368012336979224277547467390061644048)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [769322778486972753990291910461783433530063023085371452,4817527259872215459177427962882503084426281025,6302367043769831216138989596488570007373981137130225057858,307104349664727077663752260,270825949229275392853557317,3464721778521565131367052822827311199465046153250471976397194565664838,422939670229686242212179475161398420168606619918359033905583407177,28383000809648661556167891902115889816654920543144039507383788190749474890,422939670597512110417592194210778928133849373134205297825223721039,51628990819569300898866697560548051365535725860118140082896979,500954137036049498683407419134532070326362,33507709397909322960942432741179483,85080734143383199721572292067683254364,297423793991242603572084829,422939670744652638082925730014535542321932254157936953558761390174,7133802969120096351,93911471983273042151095709720384048590637021708385,422944692793911720271470198872171618514501594534466344813663273060,310731423910927149884653674,310731423892980920827297901,34388838684908397445230,6302382007352962197264624536252266204413283346127032598687,6302382017584856359229762852462952219553430621387425759392,51628500406019120187472256372324766417053612431134166770696356,422939670229683243575079690283877419787519258186256379420340437157,769322778486972753990048481927620881214124351927632038,6302292208673235083929347076855468219216838935800410718376,769322778486972753990048481914314728078807401723871401,2109704938332592719011907387562,10170359498188501920677852107690490755994861744,83315585009168182858729236280343202403780368777397,51628524925950331892561316682668003305361499280652363764252857,2248734768267211306106283581808832901759164,1267801728500530117955602399421,3990495046408524372854293446607781988714241839849998543480957409476800,51628377713584380319234512621365758850811924056975744911229250,6302307178469130882259132144063871029230467027016133034338,422942081519589799412629309553456232830391381279849905069611204965,51628966284663543194590616421204414273856850097162036479738284,51629137924164120174142752556071455108485415395943721043181997,51628377713585111739129980539194038525973531583383960822956463,51628573965805081527042876684365463794705843699946757477581297,34130867976457361021279716333979744203251223363492227211933798555892859409167019264048898613211784040673202859719433772777983]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 298409832261144474941722940228315462238720464458710442770767278736797849177397183008489567830737433609367645887567205239007847181344441783717742992035280029775242324573498234278222620784453305659589939379000366870007766148142771725092914137597284760726631118901514976672215624722108064488199941566224573070799395466697647758905770381115488780491334356748426637354730624009182561543005513193329242863523922254661635236754723041741546941908401161415837375949732506932385660492530948559257601559785248716945142889569997477144136705923000642317372915827888855165494606066882468875354299944444390713014267824835830007203258871398242007908903630693703108364223573609849650389545974179415579354336787879924210861969267250927126401429232078748350097619454200881366948018456335401304304006964335657156598302118137828748495266214817363358226457064073747493197817101048791667433231751721948544229605551724586162430286288116813916435327180093680878059796221156721022909198066468189645342388914103628106169151333217659001550837931444433796388364488444260194911731822780017505742875778687439250218928792261187312590353156534685542696828184431781741755271462366305479706380486524093543010668147019565197953727853255528232471043010511358170523956353695463368053379042567625056542467254037692631424874730059803141073748133500208309409369723194540289865125169019155837137412183237017398429770843227127381833009241560809087289917295532891952369697770319651729094792585464664646131197872514934978458657951690277682443561372395174476434765490292652778990633447768635292535484890710287896093300540581394313997019173620624625667686634027222419113701790597869878104555405685326573585339124566282494226241602368642600391289273979786976359402601729207837332456053420592383871819443930543629640842319712569246714146845020377810394602659750462770871008609542938205275421548453897208279681578991830453776879191747331421417077886529092248928797965354086136179127671510065472485883484953610777538677914080060989068032198535892045424743682644840923742205945834940318541225303015723847439385190630182039748190166575671286520783854198728022375692547834288735707160083963149223052376652293366524358529955803588701065654858831509520724712622256412055710067460441220962766742523269748201618871403639444970350330440181909200151090692602702793777761679178745896536386774627185067745071430342008563294942738611313280658607028624359040598615785586869526536809983361146734574585806062130922835724135554083122992607983735338554082113550143159906425637379694502613204296506211491458331409474188259132579373340279558027885294299788040973606334516490253062845332034775934383296666763881127316486318226441383350885329688507311195964278585745495802287082643879345319867970091733338788814598667889637477891033598876600418745866036481632909632915077022334132021972850484415197639511061885523627027279834572370908199712075330286418325921829929720164584774187868458606722520)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [769322778486972753990210780819740277529299355884798503,310731423965091317998469672,37192905946661630951977,6302376029812648317972992818169686886222584944500332216874,2495990593821332564853233467947,2495973667679122206547114377772,93912765595281257871447272710674859345643079909933,304682366351142075584102958,93912854798262051507013444680861237599704605704787,51628524925956544211314623511532379939309781907068075476697684,24340129601038615233457583826256470,2003750079280363104844878359483051972805207,232516414473636391481804832592940790596578049017812420115279997401840682975834,422939670401352683745100007529629699970637708298675069178212696670,6302304185313777601346036026442291308152291859515894579807,24340010744287881575528233089516128,377257298719253816564908508498629500906265009926704092288301166831143394132585,29856974740725743968921741038109290,18422125197013582177206058525826018613738783342,3109858921414632362676747092591,92084594833146956743050639928032887190868695892694,93912587189319669139664502896660021899618615214993,769333010381134727768265476158470406921473188653122450,18580935525779334989997342729716627,6302292201365280871473185663094325320964861414765510443924,17971592004030897061868824985033536795527681085297089244336564599086327360234988913562,422944090069473636844725687747624193447900176956983643064086479771,28383000809648661556158899647916829334292017478207165917041192924409545629,9168718792378057743943612610036638,93912810196771654445767157978220014881403777237955,769324241371310742350756234203747855168208455012369348,51628377713584380899108336952068673385039742537599893055652807,2786653352152237769050501864425484190156004710398506486349771357768565267444974539,93911471983273041258550801391804769411798953903057,30993978218240397690968363106190290,36602375751213969359828,51628377734540122527478028262650792230300313897290324518552533,769324241371310742350756234200121668239362106817168344,769333010381134727768265456312745186118181698965783514,769333010381134727768265486061991755194976430135362525,93911471983273042232225348133810138665708615549918,769322779334455526683103104871304468679817120175113212,3073746602885126633550874384006919987846725079554500920541902367507455]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 27562278301791412613062729723384174655544619443171171312235868951724602661957657494706407639130873469725432475991124445691033612393736413367440742425279399467531744842015207320761610866949032731934473873028310795744758329236095313871353532913679450819084379539253752472808127908428565522592616252649819291696496244911142129767050117757543747829571082804511118593116446215635791615192224010900278449147786823173999707624913623548840228949796236847333258382636984863401668822877252452092719911616027744235928099165295369212153245423423355602455974452141029371075201752085480946699195581632936120152559702086216768802447528152487667561271670890963241855559521012021523463380546141968816333235178470785632275131880330556569336848301034073109334325490891868428947558777411539520934280308428060586909617193172842012339088297748674679374265616973821781701297145416280283687476065938115564675561637226288391769448488389812052708963629177791527639447089258177208057008668300325004236196722382208338371802950206244197723836702176529401466080154777214773577560217096997319511862594615429314753626620407547690736979087942448762038625673561092423629460762808064547329906216096858078807358152352888474292360224574569166815674000682331830415695173240939251232282329521452167121090884471005526888164685520137669903311227123543897107142510293474208923407117323111359528557561743463717601890687914796405057667387955926179987230248123476245919301858687243161747504203165409400518355001113910959932816548751607604358962235387762249491754158571638190952206716670154943828452950389381024871253944612234793754918920459550547051531199366079393235600914763378988947707910676012882499314367557951675406271763623564945284088419121391954989146677439499316398645839285535378370636756079625895509748187419143636744002715446917016402900241232144104034139296308472356521925100208701403958718906313324813112271160951264569140889300910699691301499679753517690694262730065311869608046127466099077812052980655076396516836324378849801561811213364759666654396299304293025417718769934222521348633399189038068713099632935389269522447915479094999282113016818329184134197664885989649645496193807584935549701919829829263784817634614232140685217020231694389733008547907432841067409850982821357791586852604018771725870424318693581029195048033066908010566056172229756028594341095774188490173233623748174129353687795491519012484868955077086302670147551980222354489489759087030854998245770777381156163171768666554215281342260429884962165737139236703189943174654690902268558823289178460469030703309527863284977110414933139161367380061559285213736181628711291632226612192160014036649000831121369659157487689596718200569477220344915635633866225841341101257971225745481929911146504685126437030404617904463510276222703189159826556563237024068540343429882831201281064957747780529465101458477814621372766218878604764140866530891844325020541866314426085789887329327283804312215665043819161924810199730697764645791911849)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [11463802732333134919260321713144180256963740894,6302304185313777601346036026442286472448274795265264895270,93911471983273041745447517648973953590178436531501,422940675326177484284041072154544768164643746425052257208973575475,6302292210134736721251609039431848875264416507189626586420,422939670229704201144298997296457874955298734024109826281737471286,51628377758485365041209984644870454805373450976738430395270455,51628377773457719010981115583708797739770391268923578732954936,422945295272985875345491764091114050668218971251767978280529347899,2193797852054552863997659299930851659521049758666593682775271282580329378757100860,9367382077321192199683082377195321268491037059674444547389,93911471983273041258550801391804769411798953510297,769328260500813402333781403314451335740409704456045978,93912765731414807998275877950481438110940730410395,33797732176027418019228,769331548879497396866320927169818475805259342089209245,31436639010990706181534,6302292201365280800686474973341874998255473606431311709599,51628377734540122527478028262082765915527518270069523642500512,2971192717808579287289579324834,2971207226689284079517284025763,10142403264407387631141205342045604,30911660040112826115123107255895461,83086648750900361437859911517564880294,93912497986338875017043176478164197804342693512615,769322778487016320103765952062703341085168462485439912,93912765595281257384520874906783469584680765277609,93912587189319669139535742621037288397788717434282,93911471983278359387597403041416946886496105186731,422944894078047947956144963072032728777955355267385172693678998956,310731128745075742011344301,2268180606174235228270086079918,274511057093931018575781399849956984240,93911471983273041258550792921945334479911447348657,93911471983273041258550792921354912553365180106162,769322778486972753990048234326312184367637984351536563,93911471983273041258550809854285578787192256775604,769322778486972753990048234326312479587600757742290357,769322778486972753990048095657679657926327567207286198,470665931771578512436640409806406951250866558189867895992659428791,470665931771578512436640409806406951280585582646706193498033046968,769322778486972753990048095611739443637176351914247609,769322778486972753990048095657684971291213128854324667,28383000809648661556158901840526173487708116083835458065894536085960148412,57052602863395520062540340752110850583694367339506512607724989,422939670229683243575079690287862994156658200707617721263344928190,51628377713584380319223604976432377556226928100752228806477247,628634369274414292483517451341884487599665331297407522977156089280,5149866553485148773063016861167677443317866266919591489208800215221697,51628377713584380319223604311493831388674898101100633562465730,9367382068550799675040207078177025716525097302809158010307,54642195797007034649227397613599156197512634300100700419802564,472311436328899718478795378998936189537148345970038661700245177797,51628377713584380319223604311818429181370563064053097024505286,7700026920088712597146325512498766287903145940539428128199,7700026920088712597146325512637479645519248171048748303816,939944692393641674456338563537446908928737619798312393,467374922656936100352330471449269160055083904638683985230453949898,628634369274414292483517451341884487599659282831440741089729234380,6302292201365280800686475135680399332796215174072003118541,272320717847936014462297303334506084414240415795238272207303321485769398207950,3464728366766924581885256812174022932414367649627908392270375549322703,6302292201365280800686473999736650481189624949940243318224,63078620529366733595822698598390200443260272585859956718618065,3464721778521565131367053491953126953687851076785519448357528854021613,7798838331079093998469610423376971554577616703408344307829841221324538669759867527295845087743866698561013247]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 337833707958508645554198352832433959681366499950103270583759650988687951148997164989406664291068874628183482453494951178799813347365104616134968862761581511375027345312273608198517575073635225312800658432408752479820093240892177134477920621260165543918923485965573114556622051146769235973784385139239819012836784605411033948871928838454179715704841175787749736072784230963900125024506446843083993325950782326755530914612675634283679434560478993468727735940468786705884419422595446234382423575196813099618606382266170435968772910779241944156892802451984800092482455700464270156700101385494368207421582127332776127145495536103979111723893739326122482435840839220017601398593381105015310846941563197847812418191658797975125197650569473792876542837781315575336687744886933916884742735610570756342387887967320585789175337974447869850775989883494476779288182487233332604973592099538726915263668156156560758749651394254442354997652374123811047965354845527632969587211616298540390938465190452114012305929353906840289681730159936926298960226793093004024506915834780741931906834821682975055579647021630067895356705002895599509326587215909232117925532014788708809446598452703920780394970921465562034177615126466470573021958332316635904432718476370670420263516286654384760576870640794852824346331200357859400599650932573766842094693930666870315232422927438062881477661716252563802728681851156160321242628497764828125624695891923903709474834310965735016813792286367253710753050392474227778068774406543960635695848672252993548741501939887034880043199897740125685157197940114785254831191577117420353640875630998808126875094819701530683707993051852835203798587836867948805379445530976485544370213998955549607124655335526476311404171459466792792196729718213801545907706635703668084241561692489421856527106234590118601267669708421551005841013064278401385760798454993378727049792843808562556369534295719491251392173853201138955911646353391658667426037292927684643816349603932921991731538199593007089610447328910464603355495370623751575954563138281275239325137652642380842743603707568222683224826178623063872844368656349288552198113909079395561881382063926752827420397688062837319204477385911869302000359468074667111063438776075925603349523705094017303284025002360601889463315127777949400887852343978853988981686283297228975653422823294067101874871391376188402136291579930825161835338492581068996361465557300315228149674446321895434776730191252072735440010626030106335527334461633769853375688594233674438898927621344980334793681030261730837477282658341136207615822746181040510406215382062281573378839971116799435944200786497073326109797861206183279448200626668750179258599077403858270077830416375499548069842812563601950400662600514631712010125449974300609816990900739222573235662359716979266143078070404323703456950297514899213015863171469156458815284739800836073105632100432317175440677925494155374073262188974707174510357293567138013936762355723187030995901146837623093704217520467339452303466242407514405277181388091548788842470039067550249183557906065550020229392895815741998263139403233149753454906000468720)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [422939670229683243575079771968263995182435088023678616411934344714,422939670229683243575079771966934442588803068625102576483267036744,232515972465251538552656812307449698003232473730643660682893788861241119524430,769322778486972761966390051917008359245973288694236762,467374922656936100352330471441289491833194989831369036245063878237,51628377734540122259863631391660999417889887540918508808750695,51629064364378158611510225108778729077602421555618592144148074,422939670229683243575079771966934036940612204960235569936444868206,422945295861556961450678330711514903752762215594471890547752486522,769333010381134727769239130854648829950274442196600443,769331548879497396866320927169816113667254786264057469,63078620601213789157697137037742019936322313102552170029303422,232514095190283062744317160183611043773365512856761138331856314248911128020610,232514205618219670862247107128843539572881367270748348294620496271419142227789,93911471983273041258550806227508047870315652368329,769331548879497396866320927169816113667254786264057802,422944491803963745850666241662450043550688707326933771785950119935]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1100121478502747562719669484987978260976175224502671629702852087452524075370289258849411494546868918000712486723381436552792940602930447911254941788759656746628047464566191597228016931292688133302538239902605921312418028805834942952878725813954701671278003858801036175315795944572296216434222679210125624141284077631968412279046448904927315035904469954937436378322798571795509058739497467520058313567283950172972625327249490141697772125964500977219194887596846144964236246649969209791266623618283830499873524355123919460515018277214423473314960740714708810238162377476234133826614387524352876229153119719459923443291912240136726214080946373753156679073619982170069463273581886716017695664510388550571493100241145053161573196588844972886285763457402748539717553217840314336084866912921157781952176984820300143294049976465471764710978764904798147226444275640153087501420563838251546898070474314987102388520162178824043320492339829753390257495249702099602750871980626834604434800897803767882845457851692509521458486747282650026727204776924201253319379662648151212609163685519933274271348419633299216114329646818977465457505001095186776607853236697989147801561389017225514559502053300161065643659271659028948388853502202390387017739930378788481147564280845007536563636310913343820424894321648224358177997937866292535560160780867390510459892018156948613339035345075053317506357806992685006541851971090177355219715090757917832190863081741335914197946592041687914558417331619349149442358683957182726488360983440283511431350194601083374464325827409114203536530105712933933742502577237103042458308361600257622635787542574474073010731975700471883507187827530073884069089522956843749885900695908052171485028436182345839353564366455531144235382001483985862864687242359299502907208199325341892626666101042019794288623281369878013462453433904931466146218061572033822705625266388871559392005365181852738448353491955332023752039911656571446495969147743796047396086371669749819864257026542365003251297499777160862937167584864123936594858125625374598830763082064597089585690021828704200948680357484087327682052665641439187505516319746521878816720474002272416903963961439830716340075322536899207840807443366354123565808593472067285282563846496776001268253283241853675169507154256987295795413984915597967691529727625174931770879290904217123021736658285310119228288993719723507169496871540834279355879375846499607428128441810380177592938607592362882403676038951570529043717045865250962386155116864676985350757401070723500004573502745839526300701862099491714941347024029179008109783886754618273140196542164544107030872981406897376007735031030250361790249129664586860962616472736529118456450542248578291189463519097907556629360401789476295868236031603265201950461927955564139430489483101142660830108370769928846521354821485)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1399389981974259633698326243778391369501091]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 420 s28 18432 (Replay.Compact.unpack 420 18432 1238678796761333000817216564773262283541567496163466653788887188853576453127559379160871040037980036620909633785994139021005763801932764141922753806402148205707305910351717520659591452240637740531504143762273079993823234330889293570156716556100877020485124276507181608140360482992808252626865237701176596974193449464055276656447636407841763982943762057221863868562875233209508264792769982668792678687683480496447705474151632447459819693541624720408463998363733915028994960135017974450663996723362607165406986149125183095909016350324125800311774533664080341630177888144990015554149557791833437258790287143963452340692272085875484479724305850979031161856227476934646829715944485260191877131008113508314986236394293044827556490452840642905987152827528373461011572405818939148995512115904444891731005694451537561382324304234664759507242725504648739777465514716845178009272074547115462100759423470433518965574923242661111983671669977425919734595008253513387732377254431335209793376555640607676577787838268643548386714397353859179329477714256006807926405789122187787960329758363030134922068606556453757499180142035718192267644632910358935200632699730431068252172203516906831930293476504563895573210240350864375864898266860981111961872553563081586202741968625767603087869227472923519040463509537663576465682659633654365653088686738527920590468299909825739444446746045854465197098254539116943665216703554007875405233706400775006318848997347201879304808033145385558732368706053297765756188682268767766413277978523558715465961386202532742760508252583083242421429154343881749339567001949428005313877255214340020700481908823999918026705677120324964342409745173952086116512088656708074575976833880244333363176010703300054988543278635044185514325266301146639491257781960165838147857832951209350859258903092484724352763425173295501003890032302838844001171434921325064835893329694183887859447284243139036422865645016336308626821671504990254221444211151630910627752697579566917839562726421633555873582443191837267986349411670356436766606240148057311162894744397036687471252784623965637730004693355068604304063025819137899661111326086884897581740392446617578533848896784815564364338749423204346993370898462797046755732140717877528778550384005542231324567430556177299698397090303559791461747661175048727108106)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526859073621378882441142384504675572354198460080011595481088 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))) 18851
  rw [show get s29 18851 = 231584178501592337526859073621378882441142384504675572354198460080011595481088 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have bit8 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337526859073621378882441142384504675572354198460080011595481088 : Nat).testBit i → i=45 ∨ i=52 ∨ i=59 ∨ i=113 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526859073621378882441142384504675572354198460080011595481088 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526859073621378882441142384504675572354198460080011595481088 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526859073621378882441142384504675572354198460080011595481088 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=59 ∨ i.val=113 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
