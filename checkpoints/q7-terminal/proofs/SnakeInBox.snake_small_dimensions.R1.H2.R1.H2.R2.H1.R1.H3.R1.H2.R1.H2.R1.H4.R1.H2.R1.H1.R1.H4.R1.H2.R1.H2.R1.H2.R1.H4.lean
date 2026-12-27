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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 79791760605864921497911300)) (.fork (leaf 92918464454789) (leaf 92919001325701))) (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 112709673787525)) (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 25840603766799)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 44531361882121)) (.fork (leaf 44532435656717) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752)) (.fork (leaf 6493974569610265067656) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 98416291111043))) (.fork (.fork (leaf 116008477155459) (leaf 116008611373187)) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (.fork (leaf 15944596496403) (leaf 46730922074131)) (.fork (leaf 46731190509587) (leaf 15944596496389))) (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46731190509573) (.fork (leaf 83418980840616371454885892) (leaf 99516071190675)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)))) (.fork (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 47832447000599) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)))))) (.fork (.fork (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118208171532435)) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 31338296188951) (leaf 48932092846103))) (.fork (.fork (leaf 31338296188949) (leaf 31337759285257)) (.fork (leaf 48929945329673) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))) (.fork (.fork (leaf 119307280507029) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 50031738707987)))))) (.fork (.fork (.fork (.fork (leaf 85232590831888008332066826) (leaf 120407194820755)) (.fork (leaf 8043618171440365453450) (leaf 18143888236557))) (.fork (.fork (leaf 15944730714125) (leaf 51129237069837)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 18144022454287) (leaf 52228882915351)) (.fork (leaf 52228882915343) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 88521357615255)) (.fork (leaf 88521357582479) (leaf 122606218043535))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (.fork (leaf 53328528793629) (leaf 53328528793625)) (.fork (leaf 53328528793617) (.fork (leaf 18143888220177) (leaf 53328528777241)))))) (.fork (.fork (.fork (.fork (leaf 53328528777233) (leaf 53328528744465)) (.fork (leaf 88521357598865) (leaf 106113677910169))) (.fork (.fork (leaf 106113677910161) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 23641983311875) (leaf 28040164040707))))) (.fork (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 98417767637123))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 24741763391523) (.fork (leaf 55528357404707) (leaf 55528357404677)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 99517413499043))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229436549) (leaf 8412526040113556504708))) (.fork (.fork (leaf 1368103) (leaf 88859811120682653817520134)) (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875364007))) (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 97318121824393) (leaf 128104984289447))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 97318121808009) (.fork (leaf 101716168319113) (leaf 6789194545579406164104)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 32438613270563)))) (.fork (.fork (.fork (leaf 58826892337187) (leaf 58827831877675)) (.fork (leaf 58827831861283) (leaf 129205167055019))) (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 1417261) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 131404458746023) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (.fork (leaf 26941189365777) (leaf 62125695688749)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695688721) (leaf 62125695672361)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 106114751783057) (leaf 106114751733905)))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 1466419)) (.fork (leaf 63225878470707) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667)))))) (.fork (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 103916265447573) (leaf 101716973625493))) (.fork (.fork (leaf 103915996881045) (leaf 134702859460773)) (.fork (leaf 134702859460757) (leaf 6936804533563976614036)))) (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 100617327796375) (leaf 7010591510958326464662)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524279136281) (leaf 66524816023577)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 94298575369917379513745432)) (.fork (leaf 106115288719541) (leaf 101717107974313))) (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 136902151184567)))))) (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136901614182553)) (.fork (leaf 1531963) (leaf 34638576050203))) (.fork (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 1548349) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723570745373) (leaf 106115557187765)))) (.fork (.fork (.fork (leaf 139101174472891) (leaf 106115557138605)) (.fork (leaf 139101174472885) (leaf 9298010295745849426076))) (.fork (.fork (leaf 1564735) (leaf 34638576082975)) (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 69823216607263)))))) (.fork (.fork (.fork (.fork (leaf 96114251527134608588390430) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691405471))) (.fork (.fork (leaf 140200686117051) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 105015642808479)) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 1581121)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228420168508112928) (leaf 106115691421873)) (.fork (leaf 141300197744829) (leaf 141300197744801))) (.fork (.fork (leaf 141300197728441) (leaf 141300197728433)) (.fork (leaf 141300197728417) (leaf 7121298999747529801888)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125908377215173) (leaf 117111478853765)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 57729259987013)))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 7181279307)) (.fork (leaf 7181393995) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 44535388921869)) (.fork (leaf 42336231399437) (leaf 51132458688525)))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))))) (.fork (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 114912724066449) (leaf 8855446076609906966728)) (.fork (leaf 8855446076609906966672) (.fork (leaf 1728595) (leaf 63227757764691)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 1744981)) (.fork (leaf 51133264076869) (leaf 102762974726248130400632900)))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307530389)) (.fork (leaf 117112149942421) (.fork (leaf 119311307415701) (leaf 9003002018649834406084)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689)))) (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103972048137830297584173128))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043033) (.fork (leaf 136903762026697) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))) (.fork (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)) (.fork (leaf 9150593986187708924056) (.fork (leaf 51133398212635) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 53332555816989) (leaf 68725718605909))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 53332555702301)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 139103053766869) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)))) (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359)))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (leaf 140202699579551))) (.fork (.fork (leaf 9371954918371161194702) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 1859683) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 63229100089443) (.fork (leaf 63229100056611) (leaf 133606166798563)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 57731139264581) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474179749)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 135805726941383)) (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))))) (.fork (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 66527500738633) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 136904835916005) (leaf 128108608659625)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 132506789388457) (leaf 136904835899593))) (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 132506789159081) (leaf 136904835670185)))) (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 1925227)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 131407546245323) (leaf 138004616011979)) (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 131407411765419)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 59930565189677) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930605)) (.fork (leaf 62129722466349) (leaf 68726792429613)))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104127639781)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 139104127590605) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298240007367613317292) (leaf 1957999)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 132507192058031) (leaf 140203773485231)))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (.fork (leaf 62129856946257) (leaf 62129856913489)))))) (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129856716849)) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419314385) (leaf 8892402629997261095088))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 64329148571733)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775)))))) (.fork (.fork (.fork (.fork (leaf 69826975260759) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440295481)) (.fork (leaf 70926621024313) (leaf 66527500640313))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141303956299993) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 9187586568371679461560))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068411)))) (.fork (.fork (.fork (leaf 69827243696235) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179)))))) (.fork (.fork (.fork (.fork (leaf 140204578857147) (leaf 2072701)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)))) (.fork (.fork (.fork (leaf 141304224653501) (leaf 141304224522429)) (.fork (leaf 9335178535360133824700) (leaf 2089087))) (.fork (.fork (leaf 69826438225983) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 141304358985967) (leaf 141304358953199))) (.fork (.fork (leaf 141304358887615) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401)))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023743073) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889525345) (leaf 70926621089889)))))) (.fork (.fork (.fork (.fork (leaf 141304359002305) (leaf 141304358969537)) (.fork (leaf 141304358904001) (leaf 141304224751809))) (.fork (.fork (leaf 141304224686273) (leaf 141303956250817)) (.fork (leaf 9482770506747171700960) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3178761) (leaf 3326217)) (.fork (leaf 3178765) (leaf 3326221)))) (.fork (.fork (.fork (leaf 3244303) (leaf 3375377)) (.fork (leaf 3408145) (leaf 3457297))) (.fork (.fork (leaf 3490065) (leaf 3358995)) (.fork (leaf 3326229) (.fork (leaf 3211543) (leaf 3326231)))))) (.fork (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3522841) (leaf 3244315))) (.fork (.fork (leaf 3326235) (leaf 3375389)) (.fork (leaf 3391773) (leaf 3440925)))) (.fork (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))) (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (.fork (leaf 3424547) (leaf 3178789)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195173) (leaf 3309861)) (.fork (leaf 3326245) (leaf 3309863))) (.fork (.fork (leaf 3424553) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3457325)))) (.fork (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3408175) (leaf 3457327))) (.fork (.fork (leaf 3506479) (leaf 3522863)) (.fork (leaf 3424567) (.fork (leaf 3178809) (leaf 3359035)))))) (.fork (.fork (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))) (.fork (.fork (leaf 3522875) (leaf 3211583)) (.fork (leaf 3244351) (.fork (leaf 3350935) (leaf 3522881))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3178821)) (.fork (leaf 3195205) (leaf 3227973))) (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3342667) (leaf 3244369)) (.fork (leaf 3342673) (leaf 3375445)))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3424599) (leaf 3178841)) (.fork (leaf 3211615) (.fork (leaf 3277151) (leaf 3318163)))))) (.fork (.fork (.fork (.fork (leaf 3342687) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3473761) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (.fork (leaf 3424613) (leaf 3539301)) (.fork (leaf 3359083) (leaf 3457387))) (.fork (.fork (leaf 3539307) (leaf 3244399)) (.fork (leaf 3285391) (.fork (leaf 3375473) (leaf 3408241)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3359091))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479)))))) (.fork (.fork (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3473791))))) (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 9663807495) (leaf 10200743943)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10201653272) (leaf 10469212167)) (.fork (leaf 10470088732) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511)))) (.fork (.fork (.fork (leaf 12080701492) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012)))))) (.fork (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10469212171) (leaf 10470121500))) (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 1138767)) (.fork (leaf 1695883) (leaf 14227767307))) (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203)))) (.fork (.fork (.fork (leaf 15301959780) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 83572547584016) (leaf 85771570872336)))))) (.fork (.fork (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 98965710602256) (leaf 9664323600))) (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 125353990062096) (.fork (leaf 136349106503696) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 139647641436176) (leaf 85772107743256)) (.fork (leaf 86871619387416) (leaf 95667712540696))) (.fork (.fork (leaf 98966247473176) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 86871887822876) (leaf 95667980976156)) (.fork (leaf 98966515908636) (leaf 10469629980)))) (.fork (.fork (.fork (leaf 13892812828) (leaf 116558702215196)) (.fork (leaf 123155772080156) (leaf 125354795368476))) (.fork (.fork (leaf 136349911810076) (leaf 138548935098396)) (.fork (leaf 139648446742556) (.fork (leaf 95668115193886) (leaf 98966650126366)))))) (.fork (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886))) (.fork (.fork (leaf 125354929586206) (leaf 136350046027806)) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316)))) (.fork (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615)))))) (.fork (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136354743648356))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩,⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 13] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 27] (by decide)),(m.upC 11 0 [9, 3, 27] (by decide))⟩,⟨(m.upC 11 0 [9, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 6, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 1 [15, 10, 6] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 24, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 21] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),⟨(m.upC 19 1 [17, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩,⟨(m.upC 25 1 [29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 19] (by decide)),⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 31 1 [30, 29, 23] (by decide))⟩,⟨(m.upC 31 1 [30, 29, 63] (by decide)),(m.upC 31 1 [30, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 31 1 [29, 27, 63] (by decide)),(m.upC 31 1 [29, 23, 63] (by decide))⟩,⟨(m.upC 31 1 [29, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩,⟨(m.upC 36 0 [44, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 0 [50, 52, 56] (by decide)),⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 51, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.upC 55 0 [51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [58, 51, 27] (by decide))⟩,⟨(m.upC 59 0 [63, 51, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 59 1 [58, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.upC 61 1 [63, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩,⟨⟨(m.upC 62 0 [54, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 1 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 9 5 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 12 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 0 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 16 2 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 17 1 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 17 5 (by decide)),(m.bitC 18 4 (by decide))⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 4 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 27 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 30 1 (by decide))⟩,⟨(m.bitC 30 2 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩,⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),(m.bitC 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 42 2 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 52 0 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 52 5 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 13 0 (by decide))⟩,⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 14 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩,⟨(m.pairC 13 0 25 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 38 1 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩,⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩,⟨(m.pairC 13 0 62 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395867651,36243148804,37316890629,39464374278,39464439815,43759407112,39464570889,43759538186,43759800331,81366276542477,151735020720142,81367350284303,151736094461968,81369497767953,151742536912914,310099059052563,327691245096980,362875617185813,433244361363478,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,433251877556252,59379265671199,332092513292320,340888606314529,464033908625443,464034445496356,94567933251621,112160656166950,367281180872743,376077273894952,393671070552105,19596021802,23354118187,27649085484,55572729902,57720213551,62015180848,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,178140481753144,230917039886393,195734815412282,230919187501115,178140479787068,230921334984765,230917037920318,459649822396479,477242008440896,512426380529729,442056560644162,477244156055619,512428528144452,459649820430405,512430675628102,477242006474823,512426378563656,28725121097,28725579850,398961164933269543421546572,55572861005,58794086478,63089053775,55033827408,63089512529,63086891090,34536232497912903700564,178141555494997,178141553659990,169343313154135,204529832726616,459650896138329,521224621297754,459650894303323,486039175204956,521223547293789,450852653797470,521227842523231,486039173369952,521223545458785,21745864803,25503961189,29798928487,21206896745,56109797483,59867893869,64162861167,55570829425,208931102888050,195736424386675,490440443531381,477245765030007,472846644777080,490439904563321,543216462696570,204533591281787,490440978436220,552013629591677,34536448719079703908478,244119770468479,512434434576512,525629111111809,543221297156226,512434432610435,525628574109828,543222907768965,525628572143750,244120305373319,525630184984712,552018464051337,521231599505546,525629647851659,525629646016652,31947657357,33021399182,31410196623,31409672336,31408623761,33021464722,31947067539,31946543252,31945494677,33020809366,33020285079,33019236504,26577834137,26576785562,22281818267,3664450022650534889795930886300,66311590045,67385331870,65774129311,65773605024,65772556449,67385397410,66311000227,66310475940,66309427365,67384742054,67384217767,67383169192,60941766825,60940718250,56645750955,302267762492004626020765868,274910391472301,266113224183982,266113223659695,274909317206192,274909316681905,257312835670194,547622564827315,547622564303028,547622563254453,556418657849526,556418657325239,556418656276664,538822176313529,538822175264954,538817880297659,279308438048956,266113761120445,266113760596158,266113759547583,279307900653760,279307900129473,547623101763778,547623101239491,547623100190916,560817239724231,543220758712520,543216463745225,279309511921866,274910928015563,274910926442700,279308974526669,279308972953806,270508584964303,270504289997008,560818852565201,556420268658898,560818315170004,560818314645717,560818313597142,4107749085576597720,30507002302834934255472677865918681,379611858025047785011482843,3723878398533908715133967536349,275657520292919820109484254,33946116849130403926241,295012731564574974149791971,162181069680248262223061613017412341993,218841106616742743149580524,295005647204103767823323375,30506011840789485172599468301488373,311907879299243541086212343,23909610725211147211000,2416152826,4026765564,6174249213,10469216510,36780085504,38390698242,40538181892,44833149190,3490025736,4026896650,7248122124,11543089422,37853958416,38390829330,41612054804,45907022102,129757137703191,129756063437080,129756062912793,402469848453402,398071264547099,398071264022812,411266478346525,402469311058206,402469310533919,391704363136410020340699424,391706724319651455163306273,31289353326164871090466,394124871286943072905269540,33945864629959086248229,191337842970918,200133935993127,186939257491752,472847183614249,481643276636458,468448598135083,226526510551340,235322603573549,222127925072174,235323140444463,235322064605488,508035851194673,516831944216882,503637265715507,110874169653,26714110299565811962167,37635807919851809476921,257527913381994995692802363,276870726549865660946780477,310730390442951855835975999,111947911488,102821105985,110876397890,20203726429766389912307142815322440,295012141304800008190693705,114094936394,29856974723800339790458176694391115,28558900489821163078034899138744652,461828554846805744978694478,473913975381508598435877199,2476177510334555939557612818768,494455678061052546466845010,23041778044314926414897535674814804,22068380863841420033864592079065429,295012731600610359648588119,116241895768,1911609144309427916660282003802,102822875483,1911606725867474862646328332638,116243075426,301056917940763964056211812,2416744296976998214624686018918,5709682305685905030576451060872606052309700967,461828554846805749273661801,278084965896596592349352299,19797493857452180194914308276293997,19797493857452180284986300823703920,33650536567599694778737,2387025268239992790898769662323,102823137653,85080896402689045516132031130746425722,102286266748,113023684989,102284235134,2436495720376259463441191375231,297423793991242605182685568,28042366043830084112770,229723062631056051436032387,30550979072081988686216,30551231273664879989131,113021522316,478750269027835068952154509,102285480335,696981374102783342633197795423551758406033,3819501137640591763,295004909280271238586569111,301050571450086497807700376,308304126367774272855937433,2525627403204806843238224007578,15416443861833299621844737072763297,113022505378,27747218134252147839396,3783299521305122794240196153765,470287788290532664729211308,105505984941,1938474340153056681989179226570437772317103,8600633083084023788327799076557233,470277161668759962972721586,67797605706495997883648211980384342454,84567036344,3119739471842978618173023195577,680645826161727554313344698854611398824380,28485214002356463538622,1881890119114936044387171766719,24015571433298488652639064568369600,233350725533615477018628546,696981374102704108421036125896660724355524,27009186215327559356869,105505788358,3723877189608053071708579172808,102823268809,461828407236833154376339915,3763492480381354750471275680206,10304702164991478401066422056653263,111948763600,301056475002715806500065746,10304702166201142054406405964435926,111412810199,102286004696,3773395998924588214412358717913,37192671763905632932315,19797543375053751772243895710323167,111950074336,3793203041324257920268678074850,3525797111177821447951515521507,3387150244924393752633692328421,114095002088,37339687195366940021226,102820712940,295012731672674566863458797,3723878399419406515654096589294,308303240906033340366393840,2357267556681259363553881133553,1881880445346907620353327534578,101211345395,308304126367774272855413236,2525695103050705262467712061942,1733320387077744279796490441208,297430878405763610013012473,2357267557714277038278685790716,2436495720376259463441191571965,2466273982050450724810612576766,2466273981607728867041583337983]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 50632407721503907521788460339896687829583198945416991284879963109283750823685737526168766561948803583372588920051166127448191949878431779978635077015742216081659584853753878242230797621439835112006340222183695741557771033667628247170860382592116383008371973154632987444666369439907613420759129138881943415741778576534207443094145487768131275082379000069559287762337177366291366308700147616537095475974414780147897222608283383779383634618819164395485832694923200020517625076219724215668154884685171284465315816024833789610880908346063907026240975609007299368221966224118389517749717766676828792972330780490819509226949753884839071226257668355430283299468843253579346716893837630122031472677141822165103855331246817500446414246130055255510819256565820686416655400539200343013713072610055183825781431087312073640090730005728151045375439845418711669247167889191306690200598032078194203995162299383266815935209806704962775678000231170596605839853777145353371387277195387830617317885564961663441752534295867252570609387589046619025632160514125987291248063852018700919968461557042706695867582030833325109894367769507939572797144835009360029455514316327395139904906277914014211821751267847870526321777708641176297380844172878113381567269679399212145365993137106088945455944050287988783555097067591251037869382886136096490831033477199960366424385713115483034596882879020343840925825419320074378763300396594328348712891686694497650970593329772877913097187463113369944391819774162456253576688381113919079387932957488262993829351353845152828605814124973836296425743938711151943145800605592223973626697577162390660689757340468810899164305732666705081990293365359140921402515392027602756000458630801167504589334589019895009161972738814299976052365053182287841970621091646726421784382534673313548660242423506914521500220779746959858047955297763016963944155534354367671790410105008754035122801456343708706802314793914254696120526353516892615427816021800798020510578854615332214514798637788984437555455987941847285413688819896861746153501638790321604030927139374278499978752906815223695948823983662989880380216896018308009520454189672181314088902139791973834606942873388030023797645029039266441311588130972983122389081489228470875183844219239988528039061122337393844243413702488161121722188582320480165032241258601871011324821999056479701743029259102567179082575991985821256584649309873989921872554805804157995491322008560911508828278542376902594847324638654685825541122193225770238150860110408505532287186938500583391557275159371448331159133997705638976987870531424083693882486547793900714941912479866417872855614597320896672354628987935935027631938637962809547670243959346409045026449175394895912026207313697216761059280929209479609201064867590622034885406930634747728984866111252922754379590224660827377956989311692645381353508245462385515100405368176670407431500564053207427046097701594958877921242351295690745384039581307930358317539248087118477146242186284262092253175274703444290049307339321934846123465953583924930552650257678167620185577349967772672047385910003961239434974158479982884547505057228439438815263648742852843872135178555175129804236323443768085698286880239576507118544086644454795173243517262230279487354110435366807792252804830174854515848524951350184564064871078580376755094028951730433493529556829345057231735814578464139698133229713386396918312220480077217322260828299989741363722058360899304395078301049044272576050187817117782911394484710968041526328114401296792215371593386430560122437956294548007625010305762301715918595458471976190500450828981325692150622584498782587989020117148638872594992985713581177638617874128546136937759570591772914118688201384949052545072450271347140543828882155411826484079144359611203583181104996602088566934022692259981475933494457676499428389883927928380198437479072670448532114143335767599536836080327637616485651414814216717263048661187430689300682642366927463189966887463486953414215368310124388349696278496538592945269983892398560035592527148437622504183925098933505471097805895257235770090776457409137677434751317901088413286357813201231384800044609652485500927303032477372605888737756862215809753725092286187670343003523064236801262123476167179066085769047332797935902913371132099557029346310902992953318327671604200544493314768898)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [36749283289814641971713,308303240906033336071000578,37634654943360616010244,1822452069906183584195434549765,1733320387077744297390018793990,295011697718145550341771783,24339961175909654795021939850646025,25475914766626949163754738743677451,101212262924,3654553756333927461526159757837,23041728504950476403144989771960847,29856974740725743986936139547644432,696982703330798953933988280747377105998357,3109780340941191454815375233559,99062551065,70456386216624323759461067773664432669,2050262054748691116086126285345,23041728506159402222755218484400674,111946928675,115170382372,2436495720376259463445487063589,297423351269384840449135143,461828554846790351815905833,3367340786149004507199608328746,37635916008439206875694,30992789678531565930422283925426736,30992789678531565876414272769593906,250273620774712451441103420,116242420285,479948568225676996370371135,301058541254246842370396738,297423793991242607867564613,479958604479581744309408327,70457359891139638563532955323616924234,696982703006230821012279327862065770959435,24339961175909507221069350174233164,25475914766627096899847914417197645,696982703574227489305465605738508566008398,84567102032,73112570400034631188710815710216786514,308312981777792938081489491,461828407164757958756635224,3783299521304960605267365433950,295005647204108173386584671,114097164896,115168154210,3119720129029576518541408604772,2047375332365407694500056957029573159162473,253228318989209752806616308309103350383,2416716485631858346873209000560,233350430241601706659713649,1257898213499594034883698889332,195868859424670205243167349,227305210955793596409877111,3723877189608053071699988222584,27585315141253940271372237661835898,276871759909884336914338428,2773151319101256880726643184253,30830530399284500837703066202313355,3723878398533908688737902826130,116242879139,25475914766626949163759140548285117,295006385145928715806053088,30830530399284500837764638585557729,1911609144309554043844301951717,3733780710070000138483015848678,29856974740725743914825768682164969,28558900489821458297999871284515562,28558900489821458297993274483053337,3763492480676610742045980365668,2466271564641623431916009689957,102283121579,102283252652,3773352469772257303686535320493,3773352469772257303688145933230,85080734143396498347589266646191608755,2436495720376259463445486867437,115169989622,3773388737842498116878146016247,3119739471842978618173022409720,93911472059502938805893307293547619753061334291449,169493365179624762303116299535692469247]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 124608348592653344788362005944953491484216483465279593628746311318090372588422735117375870726323686659253917741246882863706637143134395660206092356648884354200226440123390981557796693298804367459939230466223581608532350420223173084078818132363365112564336192795529076025306191544293762823725469286657975324687915488777996602611445172012201665246011764379361255317758407202724463657102495229821771261484249474146520489698243950308717404380860956536920623082622818873010650636226165565954464793957793363570465569657730182541604067551540273165865427943313369669398783150259492510795629168254864296789593705195216932638967213903411561949863824444671818967469367968788058428218109495571573260551781180335642447500067872871749169776621972101799996720304609238003680535593885837825622247874736851811882562840575568584381442045101387511103850886191338134118997901651532725132714792653180570366443925377913032349031461839867238550769451709743405257373982114926277306774164883903885369750886967361253741714499845866026034973737453530063444021360602054170241713869130228612021214066941569988783533753583200812140063928982657120502181150745486875797575290274591929819822316177145015899706917174173619274651193466845459413902820290624608094575018927129964034483735094178567646360480578822889708755737176070009282389550887113240406589160489729623155610864876138203924503919249011782478822304445992686930257774977310260497299158228797371336571580904456785446710597591460800428930010848758988850148294696186246016716268130477194616722005502502191191067069757647202142363151270494695916276046600027414178276327874977779522497148030112100371419534493934062442383299635976272242547012616731643456988130708376195002782877327853124336200853342609728294536866694959516500093863544171427934681735728434883740720012314653186340499840455758889182720919571800288478981198746249260579873125337272513511789367845228714181375313560239767750010801693690497437206633643698942180178652480376166350700543268406820755548906385556340238577424599780725289808937335797125147366784539187886629814678779357500833041262210181847624596833373189335338598839237414862432190239419556529875617403081026269874365225013695661849484775167449919165843762399259040045023056509612003277314462491294149921219407626601511995404506541379868718980693057820321302815635835645331534826931490357793783608377599708191929066293680276162961228235634104057028698566126688040928645244716029211391430244853312956882225034941777914754632682468526941169578906600369798107167828633135667988567635723759397612118006501682405699793267569797021682676620283832738819037722674702542560796781679287280864782888206541979993810004678479547052842476014257202871750669381637262643489420966451765954783861158277445643203878729991034373287631650230205330418772011458295382941433298394103157172176169695878271304734856382098941376793803911606930975866512067713092022763534070774731885559640936978064400889991566984202141797510700823331632409982421692989054852785688998673196773246821644625804367637376578970446395524228497530401641130206583393616472551697504413706632114933927828953771756673042681165984869197849812411630708)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [23041728506161468258095874416710686,30506011840789780536692826153063455,696981374102704114465517595943231577166880,85080734083956028483959120700346536994,3367345621852282965716307153955,11463802741638542334703772862729566848619549732,301050571432061101766022181,3763492480381408725488492254248,31289353326164871648298,32027223089113253712939,2292419178002394448254877134422637060822065,3109780340941191465814249509938,22717170333585490824875045145941043,3763492480381300654490599134260,111947453493,113021064246,3763492480381408776077034001463,36749337333016075899962,4100168640143597696261514990652,257527470516024240295744578,305885979580639835958940739,114094019652,113020539973,110873252934,28558900526089675536221329599468615,461828554846790343225611336,30506011840789780320504639868671049,2416716485041508486718147040330,249922448552422044946299815446302037070,1822468994867658184605565195343,24583548243775866126092999677252694,2971186667128732985185127273560,4129879201086446822859093709914,2416686261748444168401519416412,116241765469,29856974740725743914863152077509726,30506011840787714231125196656088159,295005647150034184015811680,36749283289818937463907,23041728506159402222755220095013988,105504740453,305893801864919384413312103,3819512132756870248,34831632655246777521258,28383270486465297392460310039586477680190103770978519176781569884201325678,25475944477188039748974511996179567,696981373615926283982748220930853237167217,111949288562,2466271563903663596975080739955,285340734711801393967174773,287123632921345234632269049637967238264,301057360662648111433389177,2436545287220325404174139561082,23528565756560740295538443008709755,30830530401702795198825277953578108,3723878399124258614864468776063,30992789678531565876407674893997184,2080014525801965717620751507369967074841730,454574999821002989960434820,379620269776376397172642950,37192743583977506772104,277154422952929343396249781210845090954,3783299521304906568672933287053,253903156381349691753352912505582621839,696981374102783361978372380764608531010707,9367750274891524977288076328003526235516343829036895540385,5709682307680071592390374242083761383137514658,11330150744199427563914956907231990612365382821,116241962150,29938104371886057809117016161916077,65691292666775102956408944336711229457434086825502108595459260,2436495720376259463439580763325,19959772940113096557003625862894783,23909826915584906826945,297423793991242611088889026,302267467254038449236808900,29856974733472189105270564448539845,1904778990496663456073271298785647570519006338769753043400146674105213868804838605,33649779844097590301903,36601258895891119215825,23909718829193849738454,696982702356688631741398027796764844823767,18287994119220470689261656782150674754013467872,20284846158615905638880020959696099,83086161844304760257265753474571834598,2270441056083287990353557031297974744519915,34684040540910610683117,3464771153100419061204722971955409900063644561233555972513209534289136,33059484033738884519154,288967363785980987213878520,168166733777971049906583614693181068548,232516745784439087659401864726051741037236216776529759827300742096815302022419,257528946796050265823352088,30911660040116959194711885888853273,2476113429001218344082526770458,422945898267209031056001602412439463226645943251749844887778268447,3654553752791684163433583875362,422945295861601864628366489478729339971249979859218183013448947028,23041728536384761322409794609124694,232516193536889909227271836348626266334845242656133971382684731365721168582143]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 463372697738280406693110245149843207388495908689424545836566788055093150062871343291581629368561669198529778973064751383195558935108116374148830577919321049381582991436794475695462040598999584192639836860962179138564944681313076320869624017448095882509591144932295779283352776338105527450720284560061854869345083521085446685076358671109360944525478595379928791734721483037307876547436162096195300163598311934016696216475075751732438722358369343404104872980488369887404375857596317087088830196521011598045865102653492556337545473083036246964237035192618474708296677856437989094551828018682079588714531983248735242486453328206352453452510182539973947105051089296282523342299007585469359433255251219797564776547135800165802247967509351202210468196808806939574819029776820005353393802976956411815083644509083734152585082364771462792663931691795353196728486710043134377833400501138409852777563670122523008285615500023621124494884485821508091271620326546156376323010937871921694746324309740431060573167365092805721299889918749946124735515119018469408305139697678724378265863710882453021641407042948401321634398751131622187265420538320458212664926156725873415136192650511708802800535192427161060983038252870300331358783880588012811292102241789867766352818965773193294040158987568610436812045265834515434169260144602089019793238006307214773599161701637145659539726445962627670406911784629319605537643858619500919382468649768359972349132423754494617435537266448540586519179445211900836499077523323343148558426474237144705598559101646364475735762532268387344210168327041675019608424700480188628974744017312864861821095427906619379444485108970804214611241491261783891526163150494958370513323537580489607488924271291341271928473450173714376809710958317191338557950020148095111955024487349846051919692390008417341143284713642199534036184530338513526549902772940586227756455535194694198112630883913191316169042874877503325237350713027108994518776292881235536496215475525824859177506534410782540185423800117946551940951299257600340577270768946905961115683770157413687303263500565792769589426322324493149443763167992419486649446242133125260074210090438746299060303484580518468546279738442293768433838375281215564949343469874854899189348186798210371979335260385618182991627528286240733142901256575171654163868135849285412821323352399848860264200343451704497809339541821507075517238587025747472990507122814437001804438103278111045763695480215745029057316375851911494404653970735872583400744869685687532357870798235945264732041171712172661928503987183801811826844711601624719209340935114234770965464530883142467641523618914115254267135112270158121281135664715386025041060655093385636267029354565302837390479439692978643155754768148800782763333007634354666217059533963861022167458002187830841283032398543792936699954591538070366552329973736320667814953477966730302760685741463909907740266493977313018138360999997526188341510517697578344348258510867572641211574108136791490570077931691276538608039975674475714829559527559371775091775939167979828759636318571570656293728936743491194202555873097880603308324550544517629174062425762858899136359225789450399292125836545226078579704530951878257674313)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [92815524329979949048863482869110135761901685020231,16772098722737419833344466591986353492928370260,4540129834176255653,51026462609764984193750783326479263375265251402085246488745662,682496424815379345131501797174011526086299161635821270,23909772878986988361437,32321614270791040505567,3783299521305050712447506159364,696981373615698460698393135481845781010182,3763492480381300700669818607367,256314707179050564649096986,422944492171855467128273761008748232502895949087362374552392210225,8578357881233718735502179646261493517633221225041246798945304985749479258519613378615605181159307,760353545391999973936062301884915464329250274553534355,92816594406411298482306265407561754605355304687509,8578357878746616886230190003216852411422411144812305443248803363666846420951381167481637001369496,418008781601079117303550700177009680681120024519270924269646321616,11330150730901793049931643062319053221550561234,2416686261896018120985289529300,298638623165314978459883477,2278068412813776222174371321814,11330150744199753033252507342949713139352377304,3464771155510826127593208429918852072165802585613225022703215969146867,1904778086533372154462585970168735340026864479319875644056904972775986823202740220,322075131461745800523193950987763139609431496321390231430665600970225400027135]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 48327327813694334352723758806427777123080024250486079025278108792766667659005191476813443383687794208147500274600448829480860065552414458236274097058294686106319246173255899621479501057039688472446423790090815160157749277158887936388522626612364528918692721221832588715439137929636151003440348630188368024576427975340395828547941869465006359034687400390109397152718768513800357074677720387103357784420725143447907415565490122708826510268566917982022467333523392525509808198164294781869613786687575117948504625984815992661156228058267466661085599858334070412921345075161403734295517466941776833143319992023980210681368695923094635003366975777377211320390831867159696701572648604568723422175540487078263601161809122795031059262858140424757890800459347512180969670349160309578840417313457393242430135372007417128896915038781351259723964182957792478022829631165272713751274886499468952514323875051270247609518366123764147116705830622694142181515885768067556649723587372744581147182462865648623433054222840364141331203497435796465703573597733244332893648450205258808409647698377641844772447108547249267677119790648322608080346413906370657251182949731135528434252215012750366360097553156237408228749675243961556780197372952073540718852281313615116834641164268240693024383297689357665912923511102240265504516068909286854484359290475507302575153674724780126988365222417894411422356558978147195718244437700897772398984211325074691391580492206227837156125678274457070422912405328827308455507941231614964927213610744526815557157531653072704287580482696457572672327570050347995448001326389231659227049259147001654967038839065591360018736640527999241181482115039805879166193317908177600491957850493606510826423810075802811378996013180071129717905158742535660029844322329303919211241675193111655172038562670191615504398242968527738531420407631578655270370287489625946584172839196901878022353422282201975983803444444529815418345000938763991024841423354687237993093818899283716212880059621175596293342290559904369314108245114679214361417715201342325897985900664213565375120615903344698642169844192134049880371309785179403129615561962461721633988284910032154339030889834541580549447095724060375435897906752325505687253730760532753972154706390134608997563742875184422295742757403443267072087078180540080326456112847461949981532108182449280844902304552451698537311907922050223447649703793987814059377398918146405220582894013019431538403465937870706786734443146973652557043747006186622382764159882743130168133040077169133145348333769442275276120849628145841217935690505810805837757178366070377912304499052597854124354414596567680923016191008054937889247225460317997035315783760585458461737411867077356768035855110546084655578115259908187210291922645893263123138977490144579679212612006320795424280212793812587431887441703252174924034212755452667974367155612550704)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37191554706249824999530,34240472037204135483500,102822353006,3793203037191682791817545259119,3773395996563116707419159271536,3763492480676610709047746140273,32026394321216353147045,37486702611429177890983,470287197922664710911760577,6302337110022663391926977400273013947835168789874613852436,459410703171527897864083734,304684728561435151883966743,33060384698677232179481,3773396000105323967916474636570,85080734133505069652937873131429992733,2416724951802412891149093476638,304684728561435138729613599,51628990822562457322610602774515495138825360182863890304375072,28558900523671824005096054224492833,51629113452142761515822965255412071065417451295188860961986851,51629113452142761337384315956097355658614295778341402032118052,51628770170146625147979690881234372845913322202748113141537061,6302385008913332604373582083248096419576414224321414076710,6302310171625420832587507662450642843401727510323481975079,6302340103178730383810011760044959532655443276381954677032,51628990831543750571743108234596771274073569295747469473650985,6302382007354300432556596139805156400940055719540036114730,6302340103178730383805358650624663178826957981736831981867,51628524925956544166604236109780520639672854664167357471430956,6302343099623131398290201323773891679598596145343857334575,51628990822562457322719499779206118058908361258410880638818609,3763492480381408751883483224371,188758245818256041771140290495912909109,30108185147923100735798,32174472685761461819703,34535655966783267248440,34535655962384952006969,31583672463447323908410,29517529023204852635963,36750039967126250625340,31436639013189729229117,340930363327552033328273726,442485446296811935570008383,336094069753274360757033280,336094070185619924984600897,336094070185633119124134210,319167042423459685991586115,324003335781555780356020548,355439244482730615270086981,423142632894712303955417414,423138205676134613663029575,422944693235285405837634045439689423191851627347137193307358533961,285340291935918021595535690,233350725623694065024932171,406213243949297436000262476,295005647186089374683273549,301051014243997462827768142,308303240906033340366494031,279289906697023172663089488,297423793973223807016081746,1257898213499540007081870235987,1257898213499503969488221247828,3723878398533908730530352503125,3109856503562975099229216086358,30911660032861337989466484223646039,35049271596843900279592537636477272,454574852247050402700892506,10385831787687244639828752843970913,493256788495342665231178082,493257378863210619048630627,4278468280955347790035913349476,4090253029095270880087980480870,4090301394983969988251246467432,4090301396164705704361229621610,4209143638755366494641562392940,115167762797,115168221550,113023031663,116242487664,475112864947218479671548274,475123491568991181428038004,106579532149,484794307758040261008234871,489619974782594029768022393,109799381370,109799250299,109798791548,109798922621,109799184766,109799709055,6302322144247012275083873314961986405693433598631292082560,6302322144247012275083873314961986404512841977913880779137,6302322144247012275083873314961986402446806641658410998146,6302322144247012275083873314961994868321744853625191438723,6302322144247012275083873314961986399494354796950327761284,6302322144247012275083873314961986403627398262375822301573,6302322144247012275083873314961986403922546167555175127430,6302322144247012275083873314981809162505228625798625663367,6302322144247012275083873314961986399494354796950327630216,6302322144247012275083873314961986399494715100315560352137,51628623005671524557487090196574369574486652947629708666116490,51628623017646338847438605159181940054228008827145841439840651,51628623005671524557487090196168592622142424024226623765617037,6302322144247012275083873315070940845333776005591362607502,51628966314606424926065012487802900947903858422096618012973455,51629064394321040342951947422012638567692200317210796469164432,6302322144247012275083873314961986399494354796950328318353,30255578934535570725266,34682797512225863113107,4863953572553267606,769322778486972757978787214041570326904882723431029145,769322778486972754654824778735172232745251445191121308,769322778486972757978787194220022588503422774948567455,2505892906980683546669371759008,2505885652097600298778958633377,295011403236843491831716258,2416677798529620899475105159588,51628524925950331892561317347038612282575910835373706241808805,499305107572811463172528550,897986070980790432665326748704344868022670013302512043,51628377713584380586903348690510654718065563971656818571516335,6302310171625420832587507662450656144832370228217284827573,160190553972032907164911413225865484728,285340734711818994744170937,51628377770457986454230183874499164688446288898103470133254590,308303093296032159240264130,2060145022143449308805405612483,30506962616218127946426125511301573,232516414446687964351087908269433976802780251692949088262811159909826129467849,2525695107773648276458404780490,15603949491958580872814839742059337781332143392431779350390235935720170585374877718988,1904778990938429137225693156034527381598827280688638545775448036397314858804484558,2416739461273719756116578146770,3733781919733761615448401385939,1312287004127529658985087727291440072628693,34240472021809630517719,20447046011897116604632826269276633,308312981777792936201656794,3763492480381300689674971224539,3773396000105323926129932507612,37192960029468036307422,167502525477800362327216208234809530849,3464738239794979691823871255800911583826156396721358062091913735346659,295011698492852656843921893,460619628919076135833967078,20852614922617408839291871359670759,20852614927453702359517551235602923,1208827870599468130939414827478079393405422,302267467019816075650636272,1904778990275740156654662302473888634339673361386337524508434986379905338569038321,696973397598874853089400212283006481111539,1904778990717600204201030192880811337195399928890580316735630078085073508582726133,2416735833167915194939288754678,392915945467328443730565623,8578361954808105341867350091425138479164002182654408728182088634807058376151560140809824143579645,1372182013885159197109487259096216210643455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1360882359190662977187592088059928012713595202969256755661676987746671890970704947458127518347793217512483680137803966268582681597623507600830593629808377933196594667081469931765789671547560865856810751252539881017185262381794343627565890574702072065391246508605938722625042647974502001277808341118073606757780316033390840137073448880881312956161272093500665801350891151706914144435448592506289847939764320884899302945711059695923361679966966783714592976052186674263614615296124084444891876825641334309720186419259745680712776590394780989426643765827897715075447293706662732248080868608325139931007289958595583112849034274237337777772796784320495659914830386035545385236394215637725583916223647672923248232759641319739043793622506405146940738405631248205226525277052691990849394976948218934735647801713864229201036565733975682772261301286174154080095752014549763311119338550455973266822757326897513063460887976534286129189389042918793419469201317681548343599379019926963140571364315192970321836119025215370293194288088475478059863076937832755248272398014743444504087169536034994875697745138923461528603456082420095149560147343940910704272708793971705332008278772495534944604473073351310821009984741818249337566448806901354809665463043567058367693598078287243756424558151210300889711624931860141906551756879036783564987666785149892749647638470506663877102935707397369215862465936542714122710737976807649777978595944592378218118791621533998841053651470806936863649753889492257601750373622858334225188712605186755561944784162926655258906822848903547616538699754233712559676903984220393445562936123150457119986343205123106953722171053397377963593426300835848245139355368251968648724038124255077546255265556166918251694358463356326139393445597328352313275361121438605415151747050215932092420084763940169487182433706360862212772175989613281180524773062950905551689832864526207446399919043113411355240189772970762275717905679403827529428396672411576646479862728097389421672288506141749516538772435703548562161606633207601963611659970310763459072161510687350878084984691011367556902261929385616341396816645775068976643088610830685905952026416173871760313860811377073089890672542902908996561962293637043885477096879191411298557288018238933723544475271914506394653953456409676658173185129532429470731106512188446107254197602893475507831259558037070329207830148363909269640915150277053206614713741414592532987854109096838763971520479155264666303337752712626110301642536145881100771112335633028731906289804469011902307009854903904669391718626067062698549758963135399114243875532177249314509251339510756952999362078215030298571317957636165744035311935994563518327545833084932186090108032300223559939228813833298926979699244213212835980805154858490438751197565412013787319468104772856185089693284978053925827042461732089465355169530066632217603969218123633305483662365369509563841029583206295230259335446578707275003957584168873216472087145379354011301805736665547610954086901172049514869449066840668383809973673454967041928125109885335780503730729861510325836208532469441983107014023337730111026146308391627435462191598135420590431777221549980313350033437640401563741187377133981228879123004396744238106603968481694393751451760330754793142386739220214276616625497853939080533316288413943273518970899383148828036342222232971078249695066489821408706905998805385181312115481615365523429684744925277923652675769761697628588)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3723878398533872701730917554806,279812878904908069674180437794372590201,85080896313483610685307660605618068112,2416739461273719753907621894813,27156778182317086841537,20852813059522141571217234651486914,268409573888093161519684292,2545499727155761662119159405373,3464761279671095423617183931075598322608414072104121475547120792935230,28383270479881471284303934096607874717100570138599181112868439777357503295,3723878398533314149815147076416,276872497761632885444746050,2436525944407211570107343936323,303476393019605481078004548,2416739461273719729718365952837,17039478995369703277653095779545717292116384583,424343588729932424191023945,28383351377824835179982517836442622674609290608282850530317991289726344011,2436488466673677744489534298956,232516193388585513762453372609792799966935190790473596911263568752961329208168,34978377824552296487794,8578333432325486487721067597312587051379136229499262233037299042060207181869267676722990845172669,21238924852432207531141562176202244004265404570752124842434142453730555455423347541223406873225149702560318144904718187404287]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 922743333855110233875081054056377695589380252274319133920345633496213232047730778845180391701633695508881550164673573722220146733352344270443485919209658453949937687950973176055673583401583235646130852706945222881324358454850260632914722522575392961918661734660363506753628975538400342350802047990452269386485428521259649180201930493330172275770720829307631224456927203342416789569409864521253003132220189299103855859822060596143994068091740523702441036592312802795581461485984049005995800443120898093135916159819081893193749085444869361908819155068195270601897532974111295195397247709175749780266498936116453383708577654584950055367790771028912162185826797481169131718304523196981991585364567907067325649776821593313677932606679115332259525658527885404509270760480017356061050413206928203053714044143741966113269914778476463258572587569408241493349648937289758243526917415905274514816459001868145695749258764155889864321165936751973613048714107118634192615703677991409166326679772285349063315056932189474707217626750942781520787909494326114597839048729082839453701319532543497873690305528815637514715578672259564775065030871327174366900243804510556443092395066625797414086761032870893392143516995883561613645616496238318339525484162285464632661590285795776376850480894015453170194947136288587153714347809771824758620350353005284965437568125007645684139432953750343440972528590522989740383304703903747267310632366623230044308355273525927141566768346102185533279843661023549003611496935477528815024446887730646040474583281571730954779404262259421827414170668888284159712937717502395447528231472453559736953880391768067715109522481449501244954837928984254959250317766267578461808640678067337182566312454091366144937581275049543208818044750819617584336184564957023227922927644626602702855840710254928295218691049414384206694220960758652529807300912294238331493148835453024408427219223745524962198411741071395237583513847355648128835137053166275755520646272982253906305394085311758180824715304915193694261252942287806665365663149090207744860846377076101624335335199730252065832754151724165719310146029918409137738618678795560525257992336806256591377539917554691440102572856319906127712966007376776475306247705029699146744430518179059286638684865374843762077078267432492165982544003017613003146421305022675985990427577970589749645129451643013461708096473677436713012281127346338651183684396319664756660712228547979435689466459259435566787381954393403008981825656666999575635717884100091331512444530963306147773252818611486302209145348862425599322660045047040648501300415309858033699997874332900047608321960395616342883427676969355693196622829348219019478828825166680991412618188439563142778741466548928491596706649274941799045074371558172176837921652053251164822981881256941265358785729247598605228641874489050009372317345772508471633807673620308114108825401859670503413269708)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [85080896313483610685307660606423374877,411048357058066173695499295,232516304018739833683788951700943182887518481790414212265434488774468075691043,422942483254100856851887116218797200585858429267049530445048060986,304675872664733015638187069,3763492480676610673863373528128,304682365432396758633716801,3763492480381300674281539542086,299846662153940440689712201,392916535835196397548018762,769322778486972761967282606719185846233247499005893712,37191933081186291555410,36306615475246240865365,27585225980556892053241344731946070,10304672454428764718536550725426263,305890702469599640033041497,3793181271361012626553894804570,2357271184491735884367112215643,3109858921414632362678089489502,31560479239759029987970100188421216,6302319152918803731445886556397907623301319082889140673634,2436553755900015493231129435235,85080896432399607344587011642351164517,229723062631056049825225830,37045314008291889781865,29856974723800044570495395249560682,3464741531808479636785335854496113133295856229886117133194480976305266,422944291231055125896776636621654258857468707926388020910981815412,28383162633512784452453941294530363449916220547763762321094775411777641595,769331183504126182412069899099862431407464602137959549,34831632655242214120575,2436495720228595419067758451840,3464754697251131633725906469221616249048598287076689075243343976766593,422944090290239807561429566790140954259765712473166144163221511304,51628524925955447148291975507008748076808739895652064676977805,2357267556533577324573147831438,276876482834883922386099345,696981374102832883206426034821534257519762,696981374102832883207163850541287111138452,303468423089315756156591253,3109856503562993133419739552918,168822178809387606603971444087015480472,28383162633512784452453941295422447712341154521520588365542839346982722713,3763492480381156550297638575258,2416720116099134423836301368475,2268172147088005049414071229599,259947093583189105867267233,2476177510334664067738701995170,362693684952231313743912100,461828554846816746537983142,30992789678531565876414268742540455,29856974740725743986936139279146152,2357324384901914691888170343594,3773347633478683026015574957227,2693894148418124077380078541999,380830377250577804051324081,3464734948785668815146364326468656148281577978084487797868663785561268,2287990063768852693607158783158,4209143638755366494642367700151,34481304692310739782954165007097016,29856964820279730287453196325002426,229723062631075845329591483,301050571432054504695733436,36602375944750834130110,6302292201365280866029332406357193898497825102958637259967,461828407020607583086943424,301057360770741099560049857,85080734083981415483268999769270230212,3423140386208718022,73112408130840983329384587631895944392,3763488853161210035830299434186,85080571794990405781694210867874372815,10304672454430092956116870290119888,73112570400034631188710815706995170521,261155133526676654541413595,222466703393909317098970333,11240626494312310050100074085998339775129754851,298631686324746573507534052,51629113452142761515790277544342291270880618905088039765581029,23203690676168195185877944975695079,51628721100354108502427626491552343128406226014578728005541096,696982703330798934589699265315005591985385,80808418538,2822654423304230979103673425131,30506011840789780536712617361972461,51628770170146625281784162072418111695127631838638282177420526,295009779797257610433043696,577178715886279451109385750502753301634290,270830820106540948193811700,3773352469772257303688146197749,83086161844304760256977487909752544505,276872497851704879334333694,631635859755516942799583184777927449517313,4288330689821401220373610241282,36749337333015270104323,696981374102783336583550101968689448754436,28558900518836120726619945607929093,305895129976429699126926598,51628377713584380363857781092344161204058914413145252112538888,308303093296051953671118089,6302292201365280806134983043409894504839457776603637882122,3464762926782958611970787719814023038390660878704673382607807866903820,28383337896203787335876080668633925416653561545703522629617157602142493966,23041778062448813709110373809429775,23041728506159402168703226862935313,23041728536384761556596974963694866,238184952586128548187151635,2003805897119490486601946643012169627082006,29856974740725743968868964479966488,6302367044865957427803613172946190903179590188142641454362,422944692965566190644345522106195412439663354723937674411835301150,301057360662648111432375583,35049241881443712377145271124761888,615300976753017211059428764651775691267362,256318840042486368486104355,34535601934582855081253,30830500685096632955841576960924966,296215310875440560202358057,295005647204103770776640810,295010370201167567222086955,30994037586171907878884575243017517,422939670842711396956178996702298471823338757635944387285622365487,257528356446190115056557360,3723878398533872664338930375986,3367337155682124784364033809716,696981374021653723560518189300762537139510,3464754697251131633725906469237956449936646713308360534387412289625400,34978125583382422363454,27585225986601521151314490605313353,3464762926782958588020429192038948161465254431505513079066036444503370,1911583752734730963988171496779,307088411101201899805121868,3464754695844987279223363152029665460232542412855403984804681690291538,478752777568851908727479636,170826406476395135771275545662900018523,256315298033368850871623005,33059375901157869919583,33060384775652712029538,30831481242416236046875731857120611,252571494337873805696006006368588176740,28383337892913380823006263344092002198205314143274016041613618537798475109,1260165177169609706096111527340017896493736958324055399,2297850062753611581562071129449,2268149173217337386396398689643,253898207106926586700665757332300111215,4090256657200949340478120762738,1990830052235756898354532097396,243021246520722781740604790,2047364698541441415172483304642159219187128,469077976774987722344504761,164175317381546085392101686828750544318,30506011840789780536712614140747199,63887936732457613744049014147291474005422598569533256293428954773636474294748953675494393886676761798647878983118,422945295273042748951359096370817856965105595917290232836873002486,34481304688683962324103680413310455,16772011610451812641178751372551548561714355704,1143500082278006624377034625606547019853195556913323517,7699829356852106663777013584963041409709672295508789337599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1479566620732593910856272835187568675096772657668730132269284918417417687692149520011900527722812824482029515342609962709278168261680904568985621547923677543285481214938645457897533744121948624925935777296230043527636565363989768711490537466365381016847916015206409661208761496761671588517544611807450942938612695110835560802466565347398417671622699882900362999979258571869994630577483399081143935063726611010015421892814943099826485631736575254201734335616282691035554904988748330284751644940038121961907250101325412694721582349229862519729103325851056885525058254809949055991771662865582040489799584325088495156928156851168035689347336084353512856516695516915170344831917442975549082217961280135016127460326090851872076853776641203233132768381443278033339218437987772647794646181696765794086861781067780764974018973316738811642817114676406027662913178642325160024078542774642472275177780713953756986286739555679208770570385462994237570222029938708548704292917300310307521449281035009937584558488637309074407517876711954784904560949973887842734850117959892342736871188234367009780174714260551166401919437657779121064758020914378370699875791226224854254031807629667684163508548188572093729680566540724875948965152180328278118763261343715340898121711655959766887542914709130708518826335676245177370163266081083733686524417266547826839807144430751499030900264715157498820951861468350312683090516300154199881109487572959854547507333345304844024363034293913758898150916106827938620931270270892610934298990528857156688475003621478684036949895785883089121012643908171729509386958840098128252984788278019442725391482335089454965323642211303504064986544468606492361542969534284922463919209930214360663883149568625636575551555148100937130160069770271416390760575305941727275526179922790888876175728657013314007669397828999956878911404218316184496713616325031594027035443282668100402859395046862049523887929785888992697358354887426543702217483359036324723586800389942808157386919187040020048708641671626481945470194474833374154214175472823345301164203623337978054573536490994824855202705805671383808547637283180401888762160992669501989973184699251186441786600505962205577577049964062458272623054769556574636693890211216926822432517298194202582180172596563377204399032840732076041742970426152005884395087294638898712241891391082349269900740311883512575484040704380346063062942856907758865248688091313162292257136963674804539740364707867208180394328699814802436811281322512568609414743079543522909810932602263000994118044803413336067181278655268287932669229377895308914924433597426992116329368078525788570560914708443830094715211755810805364588233230175483873006557458035974545457826881955486346709279931844916803386662654165593945785128634474099857475853888653008935029086336075510297346802706935450223139716771104998444382789980592111341186994423095041736876543533029744398750866537817837078427618570568649353100403862570637258116900686353760002507988230399058170170747648090574425102741026928225212272338401618503503552431906348624828449966170622978448402203642921279631818310334441441788562311282514821782849476728706680859035483153030175418265653728735636292978121465706745370267184456432556599897595378509505121914840380009250055140473392322027751210248175719057215238423053610299746570525041003077321110462738523649387939848901753968634431212737509371914642241980911198550033893433042584957425243507793218800731985228513273710184)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [76739629329037345210082769767741386693392491659539056216022539,127826643434194053271083632911260042682429769803853511722587261419804464811065919702736441,1822468997524277513190264512062,83086161844304760256959469112122809919,3208861485036234814373688155729,10385831803404314033131170755812958,13381906321692209088226983096428712546957139551,25475914801685945668672159140978272,44999464014933801582559176457873297511593580832916853459033732,127827372053610594905034339560864867270618525449772641227672369557795833389294513191263981,15603927238160577275060208117360815218274252941826600647509191347010887847721057263380,230707383638567763688083615109797923789889011039877363998108899481933281271630,769333008998439523470113635789729962999393458282864473,232516635248631418844587350687769818237124068145689610318356245940577206312812,92084595040053257338905141974312500178170824925065,15300296295427870979780381223368102652759207794684285118092825823215032011691519680433,12550309116493810514149240007642985102955151098797518583095742852120628439948326564221676178677759]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 6590484003733310072550981438169936683904961312031067152070819812275965255279863413705405464158163051666776895596409116293998017199527115035935128970903296962274426231197571735929764706408694054495631457645085404583503099350604145230829001413792007306868829686121096118540172006369612067968766069512056945701113282140896690657724124503165196967123610291889017343074130680495366102135834109470486781244353638050461747318743616208207741974758246928799863049259842999493690830988909431617413852979853120286132841229521291829533979375135874902367961915996491743636054844600558177927652849508665529327912698853771574533247442518293480343260296986200819806762963734081392145102492127861755506557112227322333280980813891041554474806107051908397163366068506997453351627279721028143930855915378605572391869944251691590503059699688406273276062975571606246363503378971514102706372847624059701838038316796257128703291671555848423915630526597173863388768565505504981162832202479495645813128160658981093588810088338562364475668255741495562554921102336483420559353367508013324587242659191690489291523784485054379641957445177905442763963153771884370805895284870843850932139852762713100494807074709685742396889442269248177117758027479827753015235192788792035672615305183853090633576176121972133212013272453309514075120288495772993731229928833143877711252956209263298852680219057315932472953840309851648686139223284115030848678192446904923599533065213927757383741718472778924777778252033221109278605165741546035865487644306413326394447267752546441429052885754380421928790470211081257250132877887349645864823298299163595337140775150315732254534533146523575239489771879828767862573537584339491011938594597234790501492445387477282879842984083494310999623699056490526720455135744943680079747762702703609881799047486412560979614559638026004404394779546461859424038773542419213119301561560279108700137783221144784119482499409514820664655898375131175944624794214629283197224345175400308108505357317490051959511074817781508060876476490619203173863096798667140948795680172229324870829679903833146896812893615915878052620546380808542915856754069594145253155429695918337536984966406993035487570565260801570910701380310348498886360608526437587695233303569799009186827324446259825998564383432202822688558630295203214172029842440588434787367447705508192561542578486215181543101580401323324205568482500327436624465426448699911806832006130014713328369437655843121556912216186957612568359589333742284643366707240304046119715774589499822644223582939138409051038565562302216190946238834096618265268922958496380540040763406607997571987836794736443771143030276366709955327650909222237215150666775394826707296719719835291602078021295038970204263143057642110631331621042692688622670968327699513181761177128)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [253908023169185270478725872963636601047,1911609144309572031850236911868,85080734004727865674042408792043954429,3464767863698266982987225370621969025976678229166265507130768126025986,23123185018779166221138430469644582,3464767863698266982987225370621969025976678229167299497580813419454864,4209140012420629508509377405335,22717170333585490806856248589951384,85080734133492976262689068722957361565,3464767863698266982987225370621974343132179034679122482386397409223078,28383378339416203124631350236135170260800948053344562113280096677978317276,84568179932424183672300974912351665468321416174116073570968041,3723878398533818590357076353515,1904765418681413729056556048372366857113675851084811054178205701724112490724991482,1047155863012917684396054539676483622114990377989244268260686638376846614449250537738731299327]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 418654731112292362194034708523886710310108481863893353654097965712554412317753516356606232507035166597732190007187476957357807304076984045126585987297816718947719059110401986493116423729297586370907986671641839062697871849242560947463673152368781856021535676505446201559858829012498788608329559844690115616466219707499937913110282734390312315980570855250467324156091591274289826859946604622912946081553284919792954384010235819958920683698271989444334802194874041319852136689781656536316470785227482468078208555487093794778952864462467561769274974147031978039605865652694970452283550813879735083007559810750079461699108326617405678226380563013573967421203888252602889629587405543893010746869290331263120638774566745063426812637555911153882398695642910275738151305035054559190725695482412637897729038260351011570411126507327050788465297608565083825581428646090161358518180324609134178470341443633729643513554734731012191446695408150873357549598678532318743837832813963651407591198730619302979563427989282469891164731674318249430174704254509351805756776558675155178250938413930881993577583020986048035078909399281179020806923546733217306631204591859405924094884890204143361660814279355544425937387525407441992715513188662141707461739945904729262655513339400495214717003857733912750946701592263545253472970946292708249510902238978304012744105541424012076602807575634106231888047204858522202713807957226742007886623889095311145390785287437338660443591944594116906241394433092978626584599912539702549077048370902005108349199113872078314668453051434606082062888195844166837333601005868298219577231733470591764076432493003348785389185373573022220084939471210374385156338443355880741150114596465953585759033101027656716557016689982934008006268249289709928212323136434089931493812004924793667866323391512469641305592500999506149845218320248802435185562171850852960138603670869470657064269509207721458188385625330224517628354231661906988079374693034038319608852006547932566251724186655382630929738027518255984978166237246676110706061400265284629359161120783670957683445603611146548292143081232045924822045803100329877299290413079749417392452858222654801909617820316415056581931275752349105619622012452291704846774742431269138633178587194149819032994592491837597204983103789152065051734336715591731620910450124957681006250677400489264199750033579046784653651317951606702522984123671714690640380991959332715945675250174275978696537046539439476574999786664223743186988182798372473571113113559891791860219627059987416719556736682568122258041221444418707268088181794931214692102030149541068494632564226708448720093911337673047305697256944075960410377790181666984296731572802397974984277495249606643983850349116261234682218074362090950046703525758681850147727472223321697993304958616465010506608191671984958547754397686703925628536)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [37634835091749663351499,422945295861604856321682784499752078366293729146272644912081445580,33797822254624552362703,276871759909884328860099280,20284826335851861729320266833142481,37634654943364911506130,362693684952237913229599444,51629113452142761337384315956097325948053352929214804453139157,35273525725333334074080,15416473566350498960768513977295586,1911606725867474862646596969188,5709682301696517132684382637595283649372758762,37192960029470452228844,680645826161727554313344410589044968661742,93911471983273042151105613240698331632836214694639,6302319153284179157112165898153875080231128188552496980721,33649113238778796221170,51628377713584380899113781469939448044759559153853327486657269,769326068248444532224258213207873700392800643444024055,36750039923142027223803,51628377713584380363857781091613944940725882862672155101274876,459410703171512495842435837,295004614078322860752020222,51628941800665908922946366774374063372679413022777191584670463,297430878387744801109091072,6302334118695569885550247374457073135791775636545254892289,513811036672437910421021442,233347625940143951204360963,251485055405562098671166212,2436495720228649453464509326085,422942081519589799412272443175795060216779322723300462296183513862,3723869935610413561351290266375,3367348035571725408464978879240,51628377734540122527472580421223171076237323846433933008216843,3723878398533908750318340186893,3763488853161210071018967540494,51628770125234312360887536584597480477543723687001111819363087,10304672454429650288379272804377360,23041778053986333224013949181928209,28383337873165919941724498604902077681831129974066145791550389439667020562,10304702164991478743359784409113363,20608176124192823071773857920721684,422941277927938087786421426570880877475778561777513155770430432021,20040932297552012376965537136321302,85080896363065285472934564519535354647,83086648750910034172654521025814078232,85080734083947566003203784101304640281,3464762926782688883773935628495352223712592962122011661327070349665050,70456386216586847059251190246918005531,249922448552422045979533735536020300572,2047375332365407684828060050250197219025693,1904778990717384514752255236768829262731510392501744218142368852950383909051736865,109617440305272269612466644128948348147298585486114,128617809089700860333219428829049656055407378113319,305890702577699229794444072,28383405286197628613111431275365821037933534252452465626532712157057295147,3783299521305122785448399151916,1881890118967272017599482241837,281713808976379604833346352,2080014525801965732132583763304575209906993,461847149182795861154800435,24340129601038615233457584094716725,3464762922363143275649080960944759623402421940871677998669222752199478,51629113452142761649627436446595809914631760931079029997871927,430393531643407235837731642,297424236695074984881857341,2416740668871193653455987450686,1065605694123323202886403400936096342299163153603371842,1822466577016127052733388956484,422939670818191468668324681398741139132700607922281697219400082247,2525695107773648283055474549576,308304569071606643158721353,680641838234351290371258073467804696748874,3783299521305050719057461846860,2505823989943959364494886544206,24421288964529243791253746905588566,3464748112821882185507797336346896159132726688426863818176030802617177,3763488852275622205095306240858,3464721778521589696202174126739489384703824227057317246474670354899810,23041778062448813961316353404707683,304677201316954599441965928,93912854928930480404723151382846334913818564109169,3763488851832612035582506214259,2060175245436675758910058406772,3763492480381246611295070233461,2436525943521749829174854394743,276871169560024181851693944,24502408684908899866776931010028410,3464762924773967288592891012272064032349431622858735915560620139127675,37272306354354142867972021413906551431710042628989,2525631029834655677144770388863,37488251812312496776065,307100217071619417765323650,33650104048291151487875,31288920806856328881028,307103760629918017554523014,275666374730075200696230791,24502408684908899884795727566807944,2003751402991008639111279139738506539574154,17663899846303076964073697593491385225784402828,3773394791769709966293831426962,2080014525801965721247528966218256403571603,84416120086088964778120943507185509269,51628990831541922311881446290374406922190557248482934284264342,1822452069906183584195434161047,3464762926782664366838438019573449826498081883153940047429265134101401,10385851605610567035968202602881947,93912587211118344467855423143621294293067029193642,275666523384999464892769196,257529684737870812538512301,301050276284162521898820529,6302292201365280806134983043409894504839457776603637326770,233350430349677100989064115,2525699947904541684425098732468,380830377106427428381631413,3763488853161210035821708485559,4278471909355921905637562000313,20040902579736923990031048924275644,51628377713584380899113783463781372376939429144444469806212031,5709671410667825758239147532401347876587185088,459410260377623521054335970,769322778486972754654662093507825190763792066654086128,276871169560024183193871345,23022635612053050860530,10142324016896009000306637269214195,6302376029813362007146913944702060807751609508146423636989,3464721778521736818767983088500632272068805973039426462594082124702719]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 479091560159195761708744084058832134502441527300876079820347520067034416013430024067077603423837375728380174394496507679286442292318374862089822465892857262039902142976907078098806454100550983670082307304539803986752847356056671683727979834139757359876175835696507238983054711115661339380799981672185702206319573248771451824549297671802918059480114273434190627074456687812412053458648845458055167263125852050068241959960054862861478308396361556798442176265925496482833291425096687056693643292326979047482914496278658529056753682233910810943656504705328942633631600593536101563484673278966692114654591473662746083759474031409843451190326912620266880247965502972627065253773941041414377606766640801196904137393255435437340276055314076023100731292326259856726542598442473909242490227380454742308324333701291352315543355733706363630804928310614644559652052139362461737772455811211862391003698111501104788269631100315167213141262640636261351506213958317636037579534333409171436195456410239157941954242371158039361403332423061117354766242765582265319498566586302190192291457624475968306677139552179781705045001422518733070315812832897854926937895741008822580883561582446137136823127678735806420891521158422368022626550116707378488255909123739658362163459630479628590716055586497571494151263586552471803072287055765282719350303162663352721832655464389547873375192725763876254740154865383953749949219484162267568585153472803260476448790756150429757412728859175758386906724611013407012619549742247552717951713706293770853512036959403628126624492406609569128105593344504374193676834517599630199963371718141375920564960407575712110666255559522978344209734809518174237944065625978286601192902278175553092347546766199463041171946265705707062524418337509770022212583255139733494564077662639901572687378812556621044712586710206057203811001200058733672666196244999833133880454221520094088938845255871062282136068724082936293914308908260267056467134887269118821290832200462477280712155523415613634007880772847705226134803261127163690077734538774440814120002759270025249369493688306572625081600474480258273199005932260635312771309686445029616891005964804207804542417713382055888280601473674093278408094522895246329382214006814484351282825225893302551749051291990275005287562288170219077335255075473994689040829710131223666009910606410041528306302033813817008819788468353205585267238121605673719044952924677587689731355258959936522980343454478096352208385322605374382674254306594445648885763325866192480126366467167629718960831759173354217910981961513953995197780248136988711098668815997032418935728378614011455451391082001353525418918040320597310717538993915726802595909579144182259666921185234847972893152020977543700322999481055442827742212708607833404995088870069545753769538578034774175665216246071912755015214834211091679532867334722102074829376900463831137598958389445447852211688029986390303237086032406514391697544416475171149486445208107619672527598128032096883560832434564226930291566460484549011765643813638838752944687200684612209120994867762100347412796165024407746768399691523541196835925365132197879609919770582015670211738418614952789187275419519291099721518606413796246702292243117224789397898062940384493448254791264960435010337456589833829417107715821259465817642130134560738232541492117401499931259410605029199048)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [232516303856975216162607092571357820434902808106005987687866808142127898731595,31073909396492041102154636983477433,51629088914249694331027153007585535915036388931334335104459963,301050571432061099081245884,3723878398533872686337485448382,1916655063575693999298098441904903649043648,673062992322086855621746220751357394443280409639244289200324027587,3783299521305122741461758977221,295010370147117773816505543,28383000840915257185654991802250621858884019485563120419191761624423867594,1257893375287558382342231794895,233349692191672781339010259,2060165574029938664904874796244,2436499347153718307328715695319,28383000809648661580678825378277072886937082624455240271330114623689073881,78947133716424262566805018778129599233840911829963691849295066,78143664694294767429034037731959017932579810333072295431644379,81357540782812747980117961916641343137624216320637881102247132,81960142549409869333446197701269744624968865588776068147750109,82161009804942243117888942962811924438885317817529277519897822,79750602738553757704575999824300180535102013326855088266945759,25560142364285994691201970512334766969778851941382463198863153262527795280809994429665,28383000809648661580678825378455500626597135068202846100212960304923026658,2608796699880891892337876071255128228866770804570321423643293080094072741306770659,28383000809648661580678825378455565968787763347677376548373095002272900324,177062675881594736770226696305092453169113750653120585546825983986150195049936863650522341,358266453916315033905705941444288470777912882733067325749876049075645459637478,1904750941246601917799800319990546100546029986888023073109038557188480854487344359,56377825827973983315176,430406665797251917004547305,295006385145924310243321066,2525685431496448285460955178222,5709682301696517112872505862614483629014394097,297423351251339651318588658,32765309057824266593524,233349840089919732853712118,37487819466750417216760,30506011840789780536712618436207865,297429254335577019732665594,51628990864466631197710148162899726317631035032914492946556160,664292329748109851069134687919590429304065,411052931922660649335399682,28558900518836120564490359022724378,233954513050315172841965647566342202653,422945897874812339228065678301096446284899089383596630984562746655,422943085733237879150436771671559901179644349237179747990391661857,27156904261108635739427,59262142674251631691415983146950357352943925156124479616853285,37193104116044648719656,3763492480381300654490329720110,28558900518838481963915570269693232,304675872178476213652301105,31436566948994058134841,28558900509164714169720502517015868,167502687241840722303115969454858446149,422942081519589799778539936770945723741434387356246603191052313927,304682955638128525574448456,3763492480381408787072150283594,270825949715664147240854861,28383000809650067994785482074301915583572954873184082428909159281560298834,1904750941246601917799800663302477810111201468532048450341504289353824599669941592,36749301304219057399129,51628990840523216631389834241478932182576092727528305311786332,275661800676214423111214429,85080734143368687593267697174912050527,252571494337902819915676777259990656357,4107749086650344807,51628377713584380363874118633721483251930157672626530408637800,252573928227026243896474920842174539114,41966082549763485898609319915411216832928857077546552792399286522072180077,257528356446190115055904113,297423793973223808626894194,10304702164988673883398495185708404,297422760919513692418057590,162183666145628870042725544627421128057,140910500516138316243015288225541137786,1904756372424455543703528301599481891408523227584933812603751599651037366717949309,295009337021345646195942782,233350430385732287898363265,459410260377588336681723266,307095643287906451321398660,295009337021354456516273542,31436512846421143692679,35126762546024131372424,37340155633507915408777,27747164064665387050378,37339687186570310460811,28485069849815329580428,36750166096499361031565,51628672060496801686068413473607716204826326105731644542854542,287751354254497071139169679,259946208121448173377922448,461828407164722774384027025,422944692965566190645282207859017407659680282319210451936380102034,1257898213499882300444222694803,2446402867910741228296811521428,3723869934872273547237672101269,3644649025912980940604503008662,10142413177600879592782470374499735,10385831759876785952599403114964376,422944692892006404682782895025925582195741658299288812710534751641,3464741532009469524893361125530679612176054099350003781461670440117658,3464762923568592070989413051469642440550518324337813780841185821500827,35049241881443711800614141754647964,253908023169185266345754480522927449501,3464731657776039245253083018112815099698344408766746933971753337529758,3464762922362628348167518274869404565100216594697442908010799053579679,51628990840523947605384738379512894307884746157570051236341153,37339687182169042691491,51628377713584380899151897747657126668931037129048017109165477,1257898212762012445133373875623,422941478795193620160161224264949283633824667180226850310841607593,10142324030199653918879105344382379,3464749758326169778519546722773823230553899218861268903350250172229040,10884026937243897532069148304969246812118623668,29856974723800339790458168640316853,29856974740725743986920746115442102,4468072241212073401,301058835699517911549027770,2476177510334555939558418130364,308312391463996776758846909,28383418766171564937410297161762039215883562903634198736394227086284727743,301051014171944261736048065,36602375751213432481218,4209150892753042071183293949379,2773165830933891100104580605380,276871759891869938404861381,3464757985848956384549757497641514088708155311905554670239486026622409,3723878398533872721526152504779,1731608405556183163526742601151559224482127371320913976895946900694299384729635972393763743188,422940675326108633306523542863548342811864698797797658260772660694,1911609144309572031849968477655,19311151792740029461037665420944858,3464730012271996851528237861561108476230063006907152750498529743906270,93912854928930480404663719380037766105224688641504,28383000809648862791273242476874311671425533042039940766934513364223043041,307100955878227854523049443,180784176036588914836150370941794526693,3464767862091255378935330953579021835966271247106269042685458362312171,276871759909884330202277356,10385851615281973592885236000531949,3464771155511071374786310926319918555090942930687345188843996090639862,232516856266307111862090041768485430390614674437695676519518280068623918081527,304684285605361614123312632,295005647204103772118820345,295005056854223827994551803,680645826161727560357973454610199220725244,2971186666981141018193452115453,1990830050464581201713596868094,170826244583605383750690935557759739391]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 71971423125109720380230849038957503893732770521891078866206382130792945841265027878984192956087609102540196485658440123969647645762099214891449275085557886789145031130110441827309129757306200495680573171671718227538136479820717271374927557281749370319265297956772815801043876833070175267964405381392561177814930905024752868929939437238459374673897256448677513204390359779707500377446528387816806717993712408798712678874632452960085920762162587493135915373084761201995621238482384934624388736625088220818673561242011365236688971820805068687551644997141756846351433768001499627005209767684995889674043258126675724553010556402308644921549560944174547783490996850626678804932617456939401240633079217334278117983151189254438258102108787622389012040045537053015163570633982043812392654747031421475992061090468477098514832311031536414229191465571985418857320026705701806812163864791462391889418185180262128708647608459956420877437763253244806076877201847648027182804097027601331201280431939047127720544676003562736185070641977267063622170364575403821005780192364905743694466782476768267354966537378270647017766289496074217984899878683001609669664637151026127669878425269625782489976919843386993935991823353630130833949462900697339814085480871639020692003059379727430421259105277919001412571662022838963093356543090803778739588721855774077671244607549320904968990857218737411539689093341057147561954972512888916758009052475317744537469603768168222938708672702623225778382280429893016375298241526812804390364000790387788869098518753686471401251651391534341472460529699984561474290688950538513305301700805187119764558881956156460440333809662865724697175055465730004269625361287233433074643061636529540915882467579919461821852699801506330174844001251296046777489777667463721915325295453174157971003495638415796607137666751264655262078789342984040661896992327495597172655879914117399952210249239733062437130973780810426062940636658345746609514169543191489151758831281356461155912340390080691080011228606360824180715370670906071674771164493746296488236274788082275838930647940962733098064029376323386984721922423137092684054960188321770955076543938497972162278747418372343256005661060433171684036758539906734726298653412051584235415566236813128195478371652293662147856852687963615139316326770432286230110024100628845952867890679179769874413152854832713556002663441268401283710223425074609143089620127788112831097006735955323626269743264587783268287898219554744051189963181087193569197066308548502197899780878680350429880722339808937045187010933180157632031914651994907440996669870595287422932066504062247190931515891964495759651892148511148471920079946148706747360748597760825988273584200229883741485576296042980448234669730305678473194388221416505480153497044933532713751162546085017482633815633084934239401643599118590781808556896826831308625432702288837164546189406520336528776697886910519779549276581296010110597861887951794536921692947453532610919774567210775612820019381127739608964903337211543281601670904994565420065406736880240164009934250304229995249165734989947664802261965880722092140620215459524758353087146131532247862406175112588343980621626717010670028435358024506190925671702200653471754004445709150629313649737136366716617658464939321033844891105816678175093209286140371051131450486033843811987084417310994551431700284771652911065206785378198703925505513980352212802857697846126882719364421459016354861252975074177134956910242576220888310255704103431598581604381259443740389165630776489674275177090779184)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [276875449258699078823486980,10884026937243897532080031589239174628882163240,164843095772086630362388716330688980521,259947093583189105867466283,222469359995307095705200174,422945295665436447623941766794314188950819321878395038675093595696,2297839181240535336194228266576,51628500406019120009060848271880284668638537274086897726432858,1904778989502663677739965466558832578443774018544503182340737051286827435696760420,8578349730602954389316208488313806424338685068654402764431512013026680104353571358661065592710807,422943688457634058768057253396288023707321174823687299493491287704,1904766324190750158564512335167669451204817863998523857208683337270703777354524316,232516855888818483943298800282865352463615977408612474435174183433343616853662,51628990840523216631389834242452537361152944323088769338484383,232516855888783927744821606951549102605005496631512880133167736836373913970337,307098446670588099741787811,28383405266449564492553909362017306332074630816818195748246238721987749543,210376116743724018434483881,3464771154706989213742435327773033445217485463436191956982271497905849,24340010752750362258767647353644733,83085918475215905487503445102160291571,6302292201365280806132989201485533310749346070000341264119,35273525725333334173432,257528946796050267701946107,3464721778521565134360208175993873467370495488100298948354027175421693,6964473968762996562944932541769887624381776769316983449347,680636519618447659082907559281480765581060,422944692769391784309706377069685066468224286864210503030546016025,24340010752750362510993420037793562,1938410545323262848902126572510722506499867,6302367041576195928810766032378122752279924137292213954371,301050276302181319259105094,257528356446190116398081863,199404807841017963975164590217865111466,6302292201365280833362224938558160771946727913807794317281,51628770125234312360882088078231431975192257568458243436881909,142170746155624561291766613052576062672143836801785525480801542933205778655083688508085978768384669381328078454198446203371322098812996233215]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4036553908501145846059925886690508117465436306712754383979521467920325366274241138888811355432203799540830669729291666558573439679084305399045910345813149817401632052268339163014200414630236716154926643470651737246939672905277001133586726790703992097286888289349655117528501329829803002134555681849230156961778695569757862920475998837895616675651729324980495234211249345110466281739908325976436759914473904878678710904587600795023427339651610931679011442538424560723520171744834503851320614237339722032288717865587972829222321164795745285822972827002571276822709616611124509729070986510382714591345881340763985607654082318141087466365205993472246908620981001531710810548531784183263032395611658427045442672476022935717396536022647741946062093705186395360451177672136531026353056380016129636161492455950873361598238455669435508100898902133943979344429479479564920908525703340016676170054330100610940024275157877472979278179597332120014274489520066572076223567417408455634266080581650768030156376063285503161471541564331680649974492422918470534580681510235846805634033406169946862942480827214884154545464146058403143889382830344476829991648043850880377994574547330682075570830589219432057884038465323270072590814297855989564200322787162686094120576756110459943111133968854329618696444304173680867287090764610441253332229068666707591420692585815194649103508929117772040366800296055846566433492847877999473829269502792336937738166290864539888053362164857607697916548892279972961369424796313394330838312351209013732404583744032691482035790371069303042373759764976355077691167865817305486278052366326841148377250195674663412749460048177524572462128352012186077344489735153227625530926668862474020038825650966024282844679095507017116018183376060000036649315301915333316448759335095209466970400130695367900186206063473338459139897450056984857644469590753544850097841721128512664074905539265296608189145875643104878123477262276748607377609803688013971515689197497106025272695303918019500739926669874754348280178630224497923439815356666079859327974319944044518442421042069063920233514252188360340170589797977149303543708583751296729742937460221282307361396890681178139169268828317746982091453904231895143615066603168886071393326500984076197401386855819024991470284682542312029906784430215573183837428884926560925982448064509822707839719675051572097865456848072143023197251990404447112514149776741041215240183866977706221190863654853999538667743894993079173128052479901081210764665791562592430887998687179248884826152384264955998685704799874717049003861865455104521614307089426548008086887639416875580428749712058156668008543958141011898014291960108821465243440880142520162824235981894016325938143403117234451855548464824461589264501642227660373808320380411046699842333030082455819348199536176142479436543175857439075099012900362592066308077476633572113862543558696314145935756502473743408988506849401004265183152487703264717411459054434495056688323751302228409527794955004779991792)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [256321348637542010306766929,1257898212318335824243342092370,51628377713585477159222482729538847204346351975320129241524319,15603942074025434193717034420643422663748291396184728002261065286033261896630493685860,3464762923568592070989413274482543596025470002315965664368420153895013,422942081519589799778539936770946697346612964207842163655079012454,2416739461273719729719708133479,2297839181092961383599183145070,3783299521305122776650426034328,5709682303027043301730011855023843929941485723,20122061928712178426980449050699944,10304662541236600526158422642960553,980128872225427459284588085226730316572847,691534197289249229637114900060025834219784,28383135660399669823087096873099925321853377628631507657155716236369635712,1257893376615039324939317619155,217629670166245306378136020,93911471983273041339710193888683806371832822933973,304676020473101509591968215,37634672962157171812825,19797741476890780271250157168896474,270830672514492581113637340,20447154954256502023191889649478110,307093872112330767941446112,10385831803403281015463050269534691,3724005336778148101696511551972,2456291878458515397782695324133,199392961962955412395102782254962551270,25475964284228668315058909844974055,3486185447329408450459689593320,37191446432922193013226,167502525319324692124102191981284436461,297423793973223811311675887,280497946928776286155483632,297423793991242609478183409,85080734143383199721626390246577940979,696981374102832860234769138515367879944693,3464762926782664348875485878502512624972814085325329801407166277921274,85080734143412216007620714575462935035,299844891680778949317241340,24340010751541436493220407257999870,24339961177118580614625575519529471]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 25656615766330494599976243048013208131395131481934319929218837269148971242657556519250613370235076099963626693728837954555245258898519037545964626437565022090825528185485586779051695071531854376169114852763503197069820394500999482553402814165425742858473262529186833720123595360006344429811620348950979874357821673656115925896318165962835359359144807659909674595891197185205990668869996584804303309016103506554524275392361468072079615501949480498985603098676454578185657501823414869948917573993852245398205889240763553625080161300883275980184807995994287223492555003715191079424055979961082420835524930052178392452429351673981493506832208479160163463999763129264994661223998190942484735466455588800591743911832973871294474536157915454231989755851975564575199654845646787927749568431324462118506848071618234125909037537536707737196774069863138945118088260586169246170243705117740273521046852401517194956023878073315074685054149153084151155288494463413269457152959964001460522587558342790342925760767643157605090208249092152527590275373848991499784950437431651743612774458109366014777719649852581487699619326808229155261029958820943978059536417138395531094578996116842676565546901810664400602943574218724231299330438210304417207157397233642510992260561665764958853531301198766661008594644303825081954243749475924050678556642094730171243146626460451739461777593334346227712783341801852284035353284281574818249970337798550335730975954203182785097103705520891455791973330154208031784110780375754387378359118155608675268690777746623377653507039443026867065537019765640246192753388217256405628600937769947869963132013725870759125898170815098129603216185174374184636086517878546069476437068293291231486692938747415518306089954920718617308377481122228635183932931183955836519892624061406649878566610043860252644908932370710543881886665460814390037389855666585011704875579979929335686591248635161526355984884486581754450210972732529612034730742370337530009427647765905036709086207099187447416898335384742182015410469869982586238597872892515075747429013272237046059698472756465728698858109797982546933775796651836680351175430647372699912622516913037137224880966843110581208326635079890920789654790757621564910573529792458619235567748706518956222889201331245528953789635831890194125740363554982174577678868337823242607320396170701017933803287775483322148332906289923928531507417495294505357199325179577389498261469734296238765529411545132792305368135920789653065785556157900833627656857273188549227410991876634933168313327146611217855413888764966845233281617329413687919672380460323434603785375624117865070594479434200313977866743919083020188289660519997572115999470177022309694531760393874312821579257901075289791481728936782250587541355714689081143174036355169090302363274446566711934617775004934956782728879716384399837930590882645343179769835899651327898048976371685501769881891688227287678565889425054449981582314606332451701006462851996638177078590700770690005)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2971186667128732985183248460288,14686138447473002321983193708702210,308304569089632041884658179,279289906697023172663290373,279290349526967332749224454,2287946543324916370087401499148,696982703574227463913890872693261050292749,3109856503562993133414639053327,2495990595001978371718526413329,2638439474725644838366310243411368945886218306642140641449002031185872564502342175,4103816290599479792122311665905450514641463843,3773522938349311086921941264933,259947536305046874896706086,276872497851709278186154535,232516856104539202327359111002543768161158838649797589342244646640510773406248,51628377734540122527472582415552071333489636430711734492637738,51628377713584746363791437845277078565627677402808271204952622,279290349400862145136536112,1047147903958959706634371101401030156672791111134050774977051568973543059642718057555726379592,27585225986601521151314490605480521,696981373615817339209791294231160549943884,19960000754931576289883107172821585,2047290268588636417399457410917599030323795,379621450331966111025310295,422945897874752472467157308206192091666947453944239517905777502834,1990840932863155212413169183349,769322778799237641919179544897429563895234484176857726,769331548879497396865428412015573645593652563207957169,6302340103178016645616154368236997128605835003384439417534,769331548879497396865915288884896518635386405043743499,422939670229683243940589138218680964454851700436291482467561810705,422942081519589799412272443183106219921023852521062815003900816155,3464771149885414933244545361508512815539896686923375340205885097421615,6302292201365280866029332162968248429318680361017107983214,6302292201365280866029332649775831790895601984728538196898,169497016043057934736519648833015557034,6302292201365280866029332162968248428728168377876288547792,15603949495577304652180260747091856668799352390382337002973801239568389715075953765336,1904778990717519327653042584272199499103455694383144780177161868063528637200509939,127827493388898726091764974707546596876570728120592079364784714617031998176349066376948728,1904750941246601935903967434401044183377210269500779727875852726688840358224342015]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3172886361491325920735394991829665538749075419877872498818420586416344592476958525160973596063947039163355913738265590937998536526735344861380420283207387768782131568490470834506677207564666361294342672580482549878440420108126909057639611549713838920851165527397567020525882265127512834609806467364243855016050931784447149588911370011402659479513543527109442444748963541799904429123797695793156521965481842361164780364362800692127982696134694822774910294554222055805561127321260480263486785759072032821401803203610975138367239887997894468602624400114884385042368480192802684896583165537480229521601369432801843394199990693337964113944324397012261665199047951497574383525233959274271346369276417431818389673687552653136276329453034280347879837944403936737892381864482478532864259249653106700866193848623356462545095037782389271890014234148650892519589944337356372976195567989155181604854749773986075584845871490418469821106770504498368260458890803715701322332119338869560148802711425733642793551412285157805286053375636822299941738646906002314144972164263672066984172191240619437421443295354449588683643305488403208762557754609064561853502129142951630985740994281547324945958483514875488301042770775267885234801596721739200355070452874493678603540730235534713585465169012717922635201019579849376133095832662018142598088317805413765076646242569486116313176360990617715425440707965223723597311405545352197851337694759141187613911613187742069794562554837503610698936798864576134488675795789509112579402097547219340072489480772695039527251719424469144171090283049444638584087505685724030805887714261700295848138843468086091668133356190654277447093604848579407143205940109544866768620849244891295844597128595328780325148664739526523413867348548986463575646465992569442407387280644962366090806422352372284885046198971471508652824329441363885357248139053962811111532023823992598161501658568632181714349349563074897781141698879026465696930883503894826551075516484251621102912672310399291422604912055417188733074747571282996685707338679345312866240800869674037923686901749484713456138260135039498724975563756259249097106696131268209492485535697487664833044990480345106782438176034126394443185047953309832750751154740799830233653822626501622075472214121624841318944559375124972846850376851861298410239905109718018288560969467058107162190286576627663338613916167179545602462736936706266039802917143080301199735790831376527086306437422094306611109333507221465681627753433108358783137063363203164829237808035877360145169061527050486894817921755346842410916048272431606511563232125192987279266289672578488791981384523263837765969180012958568111480162635432341261049276894649742085675943895929245251860775754275415389713358063763726658014345527172153124767465606108213959977926899528842963194283809461392923508672455982005064265779450593228818654476991909731963929213444309239367886789737006762225)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [769322778486972761966471211299835013272389130583977068,33502710378242754948205,1328614573373760725557338478020887441419376,3109858921119466405711731141750,257528208872237526721670268,696981374102832873534429055931778861935741,459410260233473144847773023,11463802732333134929160208903315624297991744864,6302292201365280806134983043409894504839818079968869920100,56375537992777484184937,769322778486999986549666850301411364856945377034022361,163510703383652418382148116492952481245,6302385000508315450945824675749584846671309909485508013558,308303093079661435233447416,24502270031995508800018014475333113,33463131062036043213756107035858185319607933313868649246651310757016022527]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 863829586664133572245703903738438382324354309879903791149392842759565438126412568899501992453479787198564293605751654724982486401883642422229990191625381302615768811452814577351953368519832053868750817364603300991510210181494947922973367637607142268653695410537754168304501001541767027026407483709137969776348258149389517031776992473615943569547755176902883882547970252077222780439671838651736648250546324787087559186941566432440956415598617354364458077829088541808468190109834790880237497114585429338994827064535916075318299845745337727007319321461037841122819400449935672847281552536905029042758703010969623744320771357163199309163372050435762410647989577999341783786320293526187614864539658645005731909057111527260555718164730254747687812211567273340367407202191045460404383907407758865533965360290285456735195742786146046413956290228744868573684938577266901618383614663957678582511387133327746218329633024637238018313769503442996433718287846634040312243441051546541604636211852393029112634106893603091820805572064500592113873540956984282225213318011573287637755093302112661026530940144777745127472827914579917032570884122513693525940990356824473708063274832918331105380321122790192348885213220968625417184164957787892915836143134468229930918536588869337090572717765366546038088527495037307700258553909938240435079517614447003780906636323039913832091877576821632842617307984525067296199819029715644796781858135304702851584596000079524017563614235432290476733398734165184395128234003621085729536097734055323915703562665295514345357826393562326000864555466413715036527636778179779351062652505111303695916824460060994451398233342312819900823410334327443800395902731546307080999564168640774184915386840351317148361343355438784673363438203648984181839938984752212442596409687144929168952705474633793390902302822506340755124393528218940241612473422335569412282855838897620473338633138704390424861836049197420841815692698680715278112361806117924133161601076924105478688049690581509688555097380994913267535694141811601721884668605706275930894812740959400861297804619133955426331287688318572821208858307685681276021110101723769904910892037738444054122022736221688110657471531464561888388271404348035682022720331520112467259849659003311601313472602885672802530947694675209986006783979058277481861930550210582934021064160943442114616774300136578449977378148629521184687645087875261352460060771216146923509953201865402234711437062413062700829607186258903566172385369712321504929240968070560659141359780497654686464435062883327708962955722560420241989807834603291597540863122842802880780223487476895690328173148854580925320286119714324698541545303269896078050632311676589401524311529702675012752738143968402842714452198155042863479337853851696062076188640968854597407998823538648934550313611993296040955889915607389038449442179815550366045427449463229)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [30107896884559181426298,275661653156333624854228603,34535655960183509003900,304677201370999989695065725,167502525477800362327216208232658153087,9637101283743196114111940768814648343974720682368614674051,9539021569127779227177006559077028556223121378548864134788,9931340427589446774916743398027507707229518593827866291845,10029420142204863661851677607765127494981117897647616831110,9735180998358613001046874978552268131726319986188365213319,51629064436231061562705418029754862652420395481068433413942923,304684728561435151879810701,304677201316954595143364238,82161009804942243117888942962812181938877003129790562646535823,34977837320018503052944,2495990595001978371716375031441,19797741476888418943878138688876178,1328614573373760725557338369930098065714837,163510703383652418382148109888631778966,36602159508052907962008,1709747439026171532406990828078286173449883,15659694097567212688447393966239393,19797454239743702809986264134233769,3109777922941762106782305300138,6302382007352962197264624617381937260164668589493431217931,232516856104524391580379560183628186066020618336713587257964609687452963483405,422939670229683243940455099616603149219577668345987744054739349262,3464721778521565134360208176080993728670230444242160000478547709931279,10004900213551009440117944055330774536871462332540655152912,9735180998358613001046874978552320120554564247036341169937,9539021569127779227177006559077080545051365639396840091410,10004900213551009440117944055330779373165108659010097557267,422939670229683243940455099619261929769315239775654310128092589844,422939670229683243940455099619261929600946930918889452831133576981,38874100146902976815966905225144747329753202268039009326999224072360963863,422939670229683243940455099619262903463658143995188151269272760088,21614096176952482515896813513805231099745330890273508977864219370058917938915721752345,43733697987831425037317619805210994968006781275267018337061276831980629786,51628377713584380363825085401443721901822485283481123131895581,15603719710692162910615967234984489629757271872968236758933435585626457351160829980447,1904778086533641753934279378640342492806732678367020749537796606693698173668863783,2495977296375096620244014640936,696982702843813119293798148591810379394857,6302382007352962197264624617381904617248104817925366230832,28383000809649867127565870122205922011466181482213409168209649472837693280,297424236713100378507423585,3109777922941762106782305398626,3109834742898240070094595469160,769322779334455526683184204760472506735093535789723535,245252951054120384636087392799660191633,3464721778521565134360208176059218981312093898487672887969302200856466,169494744611252732773142924253400674197,83085512609118574784933910580807905174,23042055367062242984571076682067863,24340129601038763005572956227252120,310730685590804238764617625,422945697620587954486726034053546263457003784747921403943488761803,75110144357079076757814538012160077773,20852753571901808783888054104043472,37340443892466804994002,20609434024822108522013287679406036,2286866335838755265167859120239824180391897,28383405307587178425584058588434484723669896128623515959746236355995021311]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 22216714581378416107298023024044988679876882490751384183536945256644583302360044502343294957543848473354448060950550706168389807824541792167990889994311093584785652772136973535203305236066647737687063391322132205604719333530338119918538296161114463938208985678302404374636819674493509429728687592199415447153693720222327210145706813646541655562550848603895709964956170098753231790744818496650339732001267098168942940528301647872018849682695964134794000085523423273872131319903066312539463345598161680897027576702704186022038574487424307290662427128728346116775747681153989458797390999754666757564306292886434530371509576406840339854973287686708496566614685546121427996527917435325165808828071988214965397499141017809260560526525049862639466006499704479893887573795729246288973379158030225472497524361568101213449725789716435044978632300402031271425833426873746659423591373970457479575575894535949819794914167446222919258168240017023122702238983662002726656737514345579740313363497613390931296684241689797888969834507439035653735931932471045101716466661848509281020913221556535256877852587125245977594584603094881364550087771219889703125237097813241281837398678398280837739572363176388352151482096757666891455963475406287707133195449168968996492461150409806888010872108607438872927474029374269158018143512718563467398202883659580421911415481556099561998774013420269043367195317604560035348674164341254792880152453187524974739233703397187316856674402207143687988756116048941588149216040149063921904854290764483566075943408603423667509561267283801607622359355891412210950489239109333829174863038017939122393117706564484006697457052675078181374456730148818321793728504862186323131167057268255338012553838411294192027527001746449938692349213093904039362399143198656564548233907658079154704492990183376273192103671928421103063078575684067819046069146008090179761362715807965386815641384734550390961146418185118597152352225262393193473008452408800143976541224666887892365683433153102688709857282144719894768563271580645425629516539076432378280565758527677077603872932318633542041945364462754595885739393771335262214378058336272272544865764536413229275415314785946884034581388176516664849118823167544687876339685957071219300005813294082732926581403156273837512850171838183843893890818259248726878587449294464258207491295856521453651819442181467909648283457064429883937685427538795184776194771352942087942260665956592894199112974921839144682950470817640240660715472013249249521919420672301172762532252577297096530787590206076059904098638572061055425729211130601630957038551312371289026440597331742823639672240476797466319419744354817159018822427336107239125473901205446733519210735465186715237341561804394149207121863890588701931442424583635211722103378977326931623362258200002320057443411013816222087191709226190626929166398826624366362999539711039535123194350102571776757803309103042613050384360986554448505542364776038889375745922268396755351806552495773690743768693961063337113513016499015754957894965846474375206141185168876166241071474100490023595755532656705407848532488723496414401706589969448897365429604407096832430929743421)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3464771155711325491404304026908506435994860367263612788043963496706076,77103905656923706592079835640368345119,20608839757989121035426563763089441,422939670229683243940455099619260793786009126425345716185523695651,4576211408288329765,318456628403429186076400887604385770125338232979775560780000184756892588617767,36749337333016076431410,36749391376205698674739,33797732176031713472564,34093060229597429739573,31436548934596890374198,302267762221753456221335607,379611415068972046080716856,2456306387339310277393961988153,6302292201365414686838065454225635661034432098111543750714,422944692867471506233032902186326842416864861617428892806463008827,28383405286196825144089301780228044608381484331192180365495333292585955389,249913362864823781420832196868780634174,696981374102783355931824569079836967972927,3464721778521565134360208176080995723648039059420462899930184202465344,153552027870888401300795465,51628377713584380363825095373493594109394608683077287495118957,6302292201365280806134983286897861879568685782889435410564,10304662521891426229021343541244039,6302367041576195928810766275767063386347059012993308602687,128285918037106216363040850162427179331,769322778486972754655149297291246887797785373120573803,422940876193385118864174603823440322547840762280922436289481322862,3783299521305122719464814522736,4103816290599479792122311665905450514641629553,85080896194686101006411829217623585140,305895129976414305964142965,84413848149140145748191436263905866114,104510035373382395821664052612957919237990045495747,2519868375346633054252573554735531206749592644177580958989934621878315673803207108,93912765595281257384639732871017739658940644766149,769322778486972761966958088169157738740170382743351753,93911471983273041826587063212590838555719952150990,6302292208673235111153931489656981492236439137859038261712,85080734004733910303086432145050841554,36602375933722696135124,33059375942923203686876,34535655960184314311133,28383405299359656104886609470793379808839998182464870717907914477422784991,769324972122243753977967243951494487341516322390847970,298638475717465376837382631,6302307178469130855035212588807637499031547481221020168681,51628500406026427918660917024149700084706276349903668575121898,769331915280909800077944726119247070164873400259359212,769322778486972762631085268613418524771360597792436717,93912497986343528126473376354963297287801184629231,20609433981299303024064596513796592,769322779379057020404451503086053984244741161121919473,769333741131953393219805687795992968590155531997164018,6302322144247012275083873314961986404365268025324204372468,51628941824609323489228567740741450833978785407739071775027711]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2905338301042265318147945967307006362697822563371471215710077249289283021865626972611829069640622404097710990527680424275602657219975867091245064901051515007981573855296310658926065126346706653373896831706136179149330674803341680759211557890762450955446040925104932583029103839327024555427578891326318727818759209417639576856763657232313131125788712763306584325066525561454697818360363197203405244886742880574258532961467501102506067187474836084628526217481074114952587506680665468143092088668905582578306613029403276090155193173444002341260509715895602309359391105641942280452683827065517319918004233351458565927481067346612612604052873002901783084109564855352642730343908445341579349335488872654310718149965438085291086094440393374784445730448909486009680379911719049136649910783203958486226062300432403349575836399538711448849775699532786431735633500906745201414608659895155268506815641016985081697655633121499633943838552005614570292694481538569182968713151304042400229943676111482118385841986278142507670621701520865984371433270491843889122038050607714224223575867223998655488729134215829549675652028598008237550906831005928725963693918518831016887560245086560822411051025071538212792517910274203385674924046010873650811790595947736380728263778397297622619273325297145967751754659011970186707982798943534106893194470125660594933232869746165413717458932552673433772573785321131507008128373917849922573861900841677452833143327328679166930137400999715228792214506320375996062794173551295920147569219752813122507773946759638548345472982810074028321100006886472315320112700417326313323407745057538662471750773982014543482040576104531635323955815740967168660159300821320009109507584138408467006384511998670908775995480001967456880774018364181263351582638802818040311077197301842139974188133784612785471810028168354739093735999798287721935991552616235101727863689540909739458289652056938920498360477312767257777276285237203545799929808469545631978204019446584931469609403702534109632318359954639270812786033516941362771124145766197274589103344125949642708060199467909519860632579086879535876706009335556710414393118271305520843063143545597456934842339506774254951440506449712447090865978212587347939119940137452518134265723873311513689448446941039664326672851241860697303873839704241116037340108513612205118744844873748866862810607151769641376518706919401222532254432998146360403411071471932535780081153433784335368003310058816106542426235018291867304153247027201854885481905073679339879811151251214763552292391844062438819742012306377441536180258864077208970330132504660757114151621568275934193939311826349078599126179456336490014094429878907710659066296842656937394474087765550192534003807586343984691747022493357294307131214260747415101823506534648055040028170425855616333265510394616370893177379579250363813162460155283941477172641443891355781199033906190322554403711573963008878316686035975442768184134270777383995196117052090526927771857420005904237375954111939644574014337665962563448373278513353018073648875297295175868933164644205908732236882978770164288181756677135029648589770027059840652817478146982366)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [769326433623902865610824379267820605407025732049613342,51628990822562457322724944297076853074326579157228992782053919,51628868204948928000792816527538877184079531977629648626823715,51628868204948928000798262375611292394777257341802741646144041,769322779379057020404451503086053984244741161121919530,6302379015660493281555168862104209338703695719454758842967,6302379018949095141805002190699955457169392985980349624958,769322778486972754654905908383253817792493662746980991,10304583293725074771731227631071908,769333375756544060494076136906216860829380976556389029,422939670229686242211956418706093577911850845823368230678400774828,10304662541230402149902887970321069,71783180135056067456534819369097540271,284080851911100940560028251429931547394269137384334590370377541416886252745392,15879459185294083261562702769874759899877094066,1904750941246601917799800687864317581891267595707044305678788500358904319870382772,3464754697251205202491334270113744905901683522490633654775906351624885,1047147903958959706634371101401028750479360831227559511684410309989257848496149773951961739977,500954137036069310561805299013702625374923,769322778486972761966471211299833831707975498887246542,28383337896203586468620555602625332717456504647992383603136460678808122082,232516303816527062411645617053870542491322962896286988136013087665766899561229,769322778486972754654905908353032444162351924050834190,25557103902333738253865460967060246,6302292201365280871473850033703269888770503549798012695372,167502200899823163720375942702526018385,93911650558021330853373658117935918511307953189717,2327190339960436216185440510264760351730646712931294433546864465083477289801692159]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 72383582557433999119320989325338543646576329670832142326602664517841827073192708983217149509488917434715478162002872992773714120338835620003017708536173072475931502114384581749838761664866696337397740751726396335697488444082932381600014006207698047985321629308837908251400226905496413780505616999066675873817871751167021554786712577062775418614523221435129385054800512573656644191991118033090430206501395842589693785419077459468639395248734030423956352688063594463533977324560545175392214741548530137969194511722134371204202059169912641561323245889703629491666875573279349676602800658276954414079315564807486312855029846245549806132002081548250300731648806916145970128359900135586848782820009649254973827806896448120467045418453116891987814983291442777979075724169486381858648637890490516335043950785325693806096193991596049671200335747504823597635845757581499566758592274832782631684378025443241652207902129603696859469045014141275957992856479937745023537409291717553071361913194580946066460785297805620626051948739299971259454129130265866498393640459225850949570702503903979622706746373968896827996461729319549930382915927651178268335292389509436092180373277964050123983863595738269107873262394222270137549421927736301054868637377074196927775814100400004563090162331812784700532650826647175717070267052957339169830488877352844954991132443176093870292520126043243962757341136457980876769318650021866442525439840985951723712306327397028571900367064874138605809329305118669450018847620071758160466571855953340899782738513184387872712199738374416393399489187632008084888299259639316295899400861848679360104443268164791729869533898380121086739102105999870203128523909191319329006775854583656310315604886957904466216273336560587332989790518879461450462744514070882627826249066903744098288278947290024894291560745488771343216416147983504742691061273599581620864834691044281977479494951550157050575823810214592334569987432774322589136672710190324989652936978092817217637662599733696685839695197256236506955730861001859460212098932018061020863928063441882450568067083384568190638214725058778988366336684282054333383082202848568917730688529730283522404313765768495986968271824927597768147082439898403218744612530486126441730179969678508731386501066416808788497035428342506497973247143481033702184428412454841260666173755352595189462035137446618468707461178401375425655374683276705931590445417714096355809295522898347115583055944977072342819863784147419081934771931925266057934792614048051001232102299114385234478389626685006659238583317791037421415823703101826032478843801777896673086748445316510116856689866186971201706243319386634389001270245986186563941430512605986061152242970898172044298548209795194474036986377939061649076579662066686737764953732303396703863696950954169873787875283331216858474347647852885840780147895992884792425171133210622045876749863184299981144243648830722124607446880960254298720247187999364086514292)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6302367041577266419034780590590397027264471593762583655531,769322778486972754654905908354241369981966553225540928,6302367043769831216138989596498473527688264179329418048833,769331914656488943823683248650658068857368700054320451,6302352075799429687596779361271835593759113899463046247748,299836627125164340811806021,297423793991242603572081990,2446464529916591988832194573639,35273525723131891070281,6302292208673235083921371222043503487676168821622015702347,51628917244806235798444710635864969351983020992762313405019468,93911471983273042151105613240698331632836214699342,51628917244806235798444710635864969360445501730064717627962709,310731423892980920827295071,769322779379057019739837505193596047792837630981748064,10385831768342660890769587916551585,17850659869133548515177047356356012,980128872387964064910321674725688618694065,6302382017584856359229762852472855739867713663586618750386,83086567591561058623177678062009890228,37193104124863022020022,769322778486972754654662479820078817666027882067801527,33059411727627567543737,277152800152191964793673475789429552570,84416120086082918526285916394553652670,1383075040393939018314703028761570523395529,2060180081139954184440602867147,6302292208673235083929347157985106633823520631589415859660,3464741532411204035957743319006837409937442020845408867631399691531729,769322778486972754654662479806772664530710931864040914,2109704938332592719011907384787,1904750941246601917799800687864317581935912660858859531415256711557689715618395616,232516635369951179851297693793635321365852312627579431201870148302809636746751]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 148710513001540920934170686381338116332457393437808451116646094672588978023464086590105125074860834418293596228044115311813149160370812702226504050638349222732449504275123832335684408283461749075950814433929041900389558923971351240698869877634846128070119695482683714610855874146266984146085587497303188447796505612620357395247360360689068161681240854305234464333148880904736687936043070770791410256370747038963005186516161706256468216088584136224330912922892415664391583572804668923198941393181839530002408264463289029797691337922253909366745930974388170390557926641480746821218182300039400968874987527946878611820432001567580151869763471812282061676845554817142330176511797015747558444140378601059690638833910375092919608914961251128772033736319130424178155467010508332819559214844824817837697533435535235409780205630433544513135747106248874093799562183534127710032288017925249757331589855254164251928465745632426573037687188534015351742825560663924854238504986412602835380098632135249493795657932686388985165809476390985337890618699111200092036035895412610935347094319695314658587328857216874407621989869603657456493489263496004777214725942619555518545818342190272936179806661174347690106657063856338741596981190365261740400866640317727348710819751893667833911312250227169646845214417547086336838497180879971766603296754750139151163263829419746663450762742724138622092599708903493083041422621381017938712690124898574188896806815822742001427400102776163833021299732999168034921690909127324952623274053443902500659171057941124367373476706279897934020738853850947001114957652516309357678116774201641305677521353121954324505755759405012037649070525012637962109366568194395061767845415035342739540243534590306124349848829323622753693011514399128603684571551751838678371105114767640552830370865263871894698717794650172409862820490756197139201842671653943985053674347815881910384470870931946611433240022069334726659936459082208963880025722144035868722662874825884922925313085800549925726028033564827306010170358171212634233352515607178515089795824454208333185374271536857699345495931772344340298140507133298568730957587147409787633962395123482761084872460974619801106580012624181179947022688736000110584326935373642885092454511648814903686295266600874601429360465953553722263541430486526537072356147625822157556346083347474119308181126510156136662124959680607268421438902050883051649948138707732509930848030397015104431870037512922718485863265025893996411117004055241173046885756682008933303818124201521457502671192178744916238851255749118983213357835692649734788020378676223621217249904978283226186773575776159179716503530935188268403188572040344380827033246884149270127843879118617949476471707044987309369556659677454855482857615669217015019331023132723756032400763684215827808546012463069195827071191369115337119335648102035283785393910541020053952021312105789980551157508776784467012868455563528020761950647864841054961675323574948)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6302292209403985902586822681145343483673913908167133541966,93912587189319669139664504105585841514247789917877,93912587189319669139545648563630429246936552224469,28383000809648661580678829763272710174341595946810164469100917057118156502,28383378339416203124574476996044715172577726002735815348928432039722923817,6302379014197608970799367691590672220287732197611678381932,310731423965091317998466925,6302382012835422254282710345577197873760558969403813050222,6302337113678067963632135165909123985495324517127247279983,769322779200710956488963894024019724800346910398789488,299847992139194518105274225,6302376029812648317972992818179590406536867986699525207923,304684285785505571028776820,3464771151091378614162265237115033151441763102486780395873426619152245,2495973667679122206547114375030,93912765595281257871447273919600678960272254613368,6302337114774327996101503538300736824342172672038232569721,93912854798262051507023348201175520641903798695860,51628917244806235798444710635865068399275422019330597082019765,422939670401352683745100007529629699980541228612958111377405687737,6302304185313777601346036107571929722758973555304899721146,3109858921414632362676747089851,769333010381134727768346605796885013603168977658263484,6302292201365280871473850277092217778901313318295650613181,51628377713584746363764211267184621882392641323142897206736831,1904777181024197529070286430241007075676425925764844319593554480245163792392435663,9168718792378057743943612610033616,93912810196771654445777061498534297923602970228699,769324241371310742350837363842162461849904244017510364,3464731658781135730508478351734627083673679852199620751205527023171550,30993978218240102020496085880813537,2786653352152237769050501864428477345509258399574987632887174305392820617292986341,85080896392756507735118851717140035558,6302385010740209612918938359934947715903816176166032029693,1350395305665283495510594019418558080530431]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 27341547975458440435602824756325305519932066187632166893882925900435358217263811310554848392594864905515805882231035214537457963153893772641460226043744922063293124732494259937404914166719309011408018823974144427665570012510288082529422402586272971322371926432478244950610137076073408197160476146439470681643235203866562911605160464078016815357794515410064383086782111799833299171730439914679758677620191122333308997262021781648626258308563068779530146483752284260967113068498823241645758223165705287238644329167586426290996722993876828658603918005335146791802709906211970874569661597180301054668187222124242684808338349384380421426673504988347597008088236442072850708526984178991725085467070961897973523274340908539931365149582981376767084749691401334897399547856641037044225129774828776133049253552739217000463966829177547742606660322891287136433162758873853856686713090067140376148741312105202496912927816637783579919801150264269277178719634048979373233884559486643978303006539117535317346016880698972843882207574310502272736621691302989613643441373788062951473735060507018262411915855966475241942951352539638689739604157446802532795759792290043115357300462134027885281053694489487133304218746540508216644533966806557132470574876589741917368773023060318050916108532349803418200875613240239013444899600897871770863141631638244388498992342397496129979422592923056075900504341760743078240354139341275868162471149020631828208881594111565715043758803052910806794883106955742170150153707179019070388164381005297239113548430431911302990450315338645899790520406026123056936963718792024758361459616407812181204491279506150194702321056532579300935908720388494642276330848553147345412284972611698556639619176465926521669756489115819320049662829339036891986849043422522645316802983222430322725837433630235291717092658005403774176070156951232909927823406193083664618752154402174313622528965088037576761446122613744781998221929961362816120763399867634197127200452860553496499046686198958953919567815827658793457046394683462710117743922203062198217294050747036874943446647360069733119098739149572753220862058800136641991471465643631542521895536293016702467609638509793042644190078688449690333817113220973239576494832538905575282014466595740556376918485685955860352683989927832739482751344142829470921546288387066080236126433689371808197531865917520374530220015946486049998692553046512482569208612102319272721041142020784722840504992627278439814117685243216755584675752247682546259711194538306966396829279561210717062625285110738646674483424138300719262399034703893135350727625202674712037748369581121222146152467754332155182605515957286191510882690491756457201756760503497651928827064223685168789020885547677081392056919390214622961281747793841633319348816563395489669012395892904270584224658942978290972117370437772329605193576768488768519655775128147575120286317713713046536610056176477818102904580055057696179565822934444199012180739323736742473874249028491200772273868488)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [422940876193364165680307985604821958001674932354771330956178929682,769333375756652957498766878685474941428793436292954176,25680462072491843958850,49820793185950045498406238728193544294253886742899843072800839,769333375756544060495049821317797833898634052436932681,3464769504381348040546422603646419747250724986145606780298161494079568,36602375751213969356885,93911471983273041339680444642114729566105731774636,51628377734540122527478028262650802133820628180332523711543469,769324241371310742350837363838536274921057895822309552,769333010381134727768346585951159792799877487970924722,93911471983273042232235251654124421707907808540857,11463802732333134929163842027427222456156731657,295011698492808666714126602,1263254437762058349035416018315208904063249,93911471983273041745457421169288236632377629522199,93911471983273041339680468825059313229292998408473,769325337497538745181459945575252515294789644123027739,51628377773457719010981115583708807643290705551965777925945629,51628377713584380854539518314529852176405803927014947618732318,11463938865883748674260943132254899568287070495,3464761278666783665883968863018268874893703657656057126514034002540834,9367382077321192199683082458324959683097718755463449688355,33797822252425529309522,6302292201365280806130992844076890413669467325339603089747,422945496336508605525181557765056120845770120104689280750741535060,2179035628555854973919549995350,769322778486972754654662489748990854778395309100153175,10385851600767042319981645728528728,19959802654301111958844889001015641,93912497986338875017053079998478480846541886503259,93912765595281257384530778427097752626879958268253,93912587189319669139545646141351571439987910424926,93911471983278359387607306561731229928695298177375,422944894078047947956144963072032728787858875581668214892871989600,6302337113678067963632135165859590663608609690851395156321,310731128745075742011341154,6302307178469130855035212588777926939121716022751176079715,3464731657776039245253083018123708787981208415132207793979192176458084,93911471983273041339680431336552016175700452489573,93911471983273041339680431335961594249154185247078,769322778486972754654662232218770120819541514491705703,93911471983273041339680448268892260482981261916520,769322778486972754654662093504197380089079882054154601,769322778486972754654662093504197380125135064130894186,769322778486972754654662093504197380089079882054416747,470665931771578512436685011296801416348720362212598927467506776428,628634369274414292483562052832281548845948402733952819700168046959,54642195797007034649232842131469891212928048293819608711182704,63078620529366733595828143117234708997097880986856713974561137,7700026920088712597146990126496658745839597844069568297330,939944692393641674456419693175861515610433408803453300,628634369274414292483562052832281548845942354267986037812741192054,6302292201365280806130993006415414748210208892980294498679,422939670229683243940455099620588723707579409034298466360116558200,232513542632641835668920982405312204826161213483747501393463954047569545312634,3464721778521565134360208800539975565650985420071013233544534424336764,51628917244806235798439264788766238560114214832538749056235904,2297839181092961383601331026306,3464721778521565134360208845206816130168997614188467072612878702033349,769322778486972761966471181555422965927669077699377621,3464754694839841742137673187692259938103416046029403005274395254372826,3060849016263374319271497196732044092582452946058721848477838837794476599530142182,467374922656936100352375072931686553079478061267914332968075835882,3464757989867331448948370061387451799334048028007198385573130231265771,3090491791108127265299931368891271021974834143825392321031659780090549465378339315,769322778486972762631572086057984470514652335067019765,422939670229683243940455099620588723707579409034298466358236953079,769322778486972761966471181556633958737383083346409976,28485069869609223141881,1904772655686991061318769849919429323975749302399517277237469752403185239887526399]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 17727058963824650791300681614585432465436985178435765271373923160284064906749484266707948128344804961086632107020384331625547262403655445213918797333155090939558564829539275096103923583880686076355309716862052533570777208526599001305398324892069977449799630570367690001302797548663406523494761125851755100819994650025807387595168645206021501448986131123369367213040299135773579232968528485355463916443029805489700339764557428095326196754837956834500188284949508134262218226258543494994554169877511636592166238900599252513728691743569102166191546635580466650792854911045429464964808919366078762701262625039933805511290515525109644368743867473908533279649212138203784133595202519362759858967263667663359394563186021397473597718605202372071623423172157159987502345097836551690418537180059502129446690209227186986627978931741118795633887051479834052149600552454019002726166881545844594777504722090332258168649632640876710979873034580700099256587436588521882011928335840444372349030199043462634977807149675362440433801526018380872356695155730873699590267900531157886382562276527319000014218385187929027214119906125100581938821812961102785751503254889558814578486689250803415984090428135433045057633712454742038402436746645727337066243546084127409012015797640106605084679766982922069612723226415214170270972162295911752185370563233450893808611503414418409709728057537193384635787582803934603887219005048180722295503594224433723379738467527181640952023799892621405409726009284417280489306909034427984002087659515046091573235278896916349784156944755818490424846477674730035892569866048397514269182661657169948131752637811547450145966783471854929323847760689399396005205907931873020676645287416057795873608825849424126280481325123259554849803542652934636570033821926675906137742668926584075953437820439021000679786330750652883117431587817861152087606141902912828902401378319387246931470001528823446677654153266136050979828886877443209252204344725507818598749530281385583612312085026619889888232826678092048262077057526870962670632387104617092861646306063807005289786385648628422269272903298746383713970802617397300002839683874355643895798819368383684998739860310525019614325672242668772394624213912260901711802093376767441744613165147296441141566069805435534801533346319738492884854166091248212284298740688087461599880749679794195876558298231905791210372744794460830595514136715245122222226816394772975567701319714915254321874357883710983955491934798843638906268955007108495929773384904352244435534903659618538170358161970997804079264699121391546491492703543902540037874240237308123877727439600596131532818718347638601097785426449660204641100311997467349922218636930924684155112091321804376894337473525525291828216311145417927788007489548300100683861774854573765550633406463400926605369271343101743865297690163639156567490174491738925056160603528546456335372005037609441514146777750696691549668466859829382683150036537112245740984825946623426435359105943029464196726908896095607009007946004356287051328978985761043196139288677201517729993309237354757837673553970075845923023075702968859389927221171375692227547409592029201424196473954211728385583680962580167586847507884026615032371078766583246)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [769322778487010875585408320338286821582152974258322219,769322778487010875585408320361256412154830928577739737,769333010381134732421780514920618519423698925834386402,6302292201365593092799653699181040458219958406983391296499,422944491803963745850353998554587048896147759123471869639515454453,1904777181465909250831639272842829980231302436367441480985748663247686928949623807]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 46768734273554762786262154125354360159856596037502064048324743074671191969117425522161528403489975956409000497000821069762394622076459712920053866551307555286762743911103989397990823209911720250968692964279353513116623038686295458542691207552603424430319414569851978603842383256152944897051896847532341781020904663975220547138125136793117440980716363632483316478894814385244176220145383542444583456866844497361163890482735712042733239473817101232789219282626376259019682860428750161046764865027280306786637107622414326908310959000412166268919231238459735784205412236024472228643417019634748658237383689059736882439629267352802821725169449502733967501848170301761197914315120053236709940444450293007971658884502646431201995884595454201942178334040071129703132050537363228546827840267364036811823713811497500128182163376514394664471440683373207733364065444749776510768637387985027076694604950266316497878385389080694121756638470053954189350107471370178673488728928066047700730606854493117912587149317552902262213564562104293691094536000408260950520421181527150933279476193980381789244353850369063071753791930428069992754748452028315661432769329391229620702268439810329495499852474666208854781806045456882869336471424249555061707819143872824040235252134287640632794202576934100802055080494740329332622935123951406429564499261134091343760319968885282323569447593849940800119264305144612897481829090188113580343344099781182195579542657343124769441646455329614267091196842771484916470305614278772434595493974743543822872433268982444467274645952508679496541570724096978246683742479628505210803088060999049863321032867825719623387772530761182797117592659482187854164009568206282678972196198838576222007239445684922606424451595550068991630849743273673405105093668730493977106410204984236827273459058688624050997383422925774561309874740138133053880464824731633677664467101090525299252608583505231725140261142886737405448015643888932048808388164736835563327762063798772975790224511190881676338786958605017836901176115607312625268970915541684948680626661389843843102198772320435118034966844741154355327481715208696993701080819768798958474201045449863014714076062487857313717159340582076732599612867355904676722692190007917997953349949305344002430106098900758687064947356224922412782416904005452292436814090806659294524352988230751798101903483527021944181079553915936970752779496672491638728239320712400600077708511001139580406031967969136675764654728688059208419650963863485026422947455517535548227661102528585451104436741528902877739386163423994110088033809887516218288273341223535887108888798980693472494809134990229698258641614640072686734915767982364999864569346055533039691711076265318054525407134863189617022222026325975950389100380092983012542550617924760421906704164995416125713462618569599463874570543558979253773990583142214009765789343116746739189240107405835822488)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1399389981974259634907252063393020544203963]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 188 s22 15360 (Replay.Compact.unpack 188 15360 128206079435420130922007044400200584121530257251126913567319758914823874599435601550441711584272067582662162588622528359598372882120173080231053844862027782307348419638952097078524864238917756757928166505696045742754552081047552624893927586242779473858238751009718539474780949580470860955678332676655478283363093319882920543182308371455983972044309705674713516296212041554870579330096073052409640566412369849386894225120663732533821801071027538361666602822580846148475886707727618613260314179147347927897339653640824565824731257824984306163743717985831939731826418713868417531729765688877983888541581970641982560346706196461496078753612949462031365605915386347292771507357880286523651004106824338131636392004893885286221878990895950875430428827627592591516929819450197495533697123399235731279750596104106934862562140871817761546449654246908018424758659794343120665206859732545943411325644394748336579783932206236803115682952795280737083199529248294042660636211240629704128464273466670229388500621803119322064985246982335567017928073265475538920569091465941673060)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337526859073995523301597853531564818889529566913111930326482944 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15547
  rw [show get s23 15547 = 231584178501592337526859073995523301597853531564818889529566913111930326482944 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have bit9 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337526859073995523301597853531564818889529566913111930326482944 : Nat).testBit i → i=45 ∨ i=52 ∨ i=59 ∨ i=113 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=193 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337526859073995523301597853531564818889529566913111930326482944 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337526859073995523301597853531564818889529566913111930326482944 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337526859073995523301597853531564818889529566913111930326482944 : Nat).testBit i.val → i.val=45 ∨ i.val=52 ∨ i.val=59 ∨ i.val=113 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=193 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
