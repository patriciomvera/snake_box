import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 7231862348606289805445) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110510650499205) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 6198790635083801870468)) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 7379454317793767399558)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 95117487743109) (leaf 112709673787525)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (leaf 7527046286980976582794))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 25840603766799) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 44531361882121))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)))))) (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 45631276212227) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 85222285795459) (leaf 98416425328771))) (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46730922074131)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29139004465171) (leaf 46731190509587)) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)))))) (.fork (.fork (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 30238247673875)) (.fork (leaf 47830433718291) (.fork (leaf 47830836387863) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301523) (leaf 100615582834835))) (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))))) (.fork (.fork (.fork (leaf 119307280507029) (leaf 119307817394327)) (.fork (leaf 119307817394325) (leaf 119309428072601))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 32437673631771) (leaf 50029859676187))) (.fork (.fork (leaf 32437539397651) (leaf 50031738724379)) (.fork (leaf 32437673615379) (.fork (leaf 50031738707987) (leaf 6862900449933387776138))))) (.fork (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 18143888187405) (leaf 51129237020685))) (.fork (.fork (leaf 51131384569877) (leaf 85835946946058649289785356)) (.fork (leaf 85837127537679366701088780) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615255) (.fork (leaf 122606352326807) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (.fork (leaf 18144022470673) (leaf 53328528793629)))))) (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 18143888220177))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53328528744465) (.fork (leaf 88521357598865) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 8264866511433774596240)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))) (.fork (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894341157) (leaf 55528894275589))) (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412526040113757855906))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113757855876) (.fork (leaf 1368103) (leaf 25841275035683)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 30239321546787) (leaf 56628003282983)) (.fork (leaf 56628540153895) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 31338833174565))))) (.fork (.fork (.fork (leaf 31339370061861) (leaf 26940786647049)) (.fork (leaf 57728185999397) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 58827026571307) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 129204227498147) (.fork (leaf 129204361715875) (leaf 8633913990596238000266)))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 59926403964941) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))) (.fork (.fork (leaf 130303739125901) (leaf 130304007577765)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))))) (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189316623))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)))))) (.fork (.fork (.fork (.fork (leaf 131403519221931) (leaf 97318524477583)) (.fork (leaf 131403519221927) (leaf 105015240155279))) (.fork (.fork (leaf 96218744414351) (leaf 131404458746027)) (.fork (leaf 131403384938639) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 26941189333009)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695688745) (leaf 62125695688721)) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (.fork (leaf 62125695672337) (leaf 62125695639569)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 132504104607919)) (.fork (leaf 132503030849681) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132504104607889)) (.fork (leaf 8855234388183685070992) (.fork (leaf 1466419) (leaf 63225878454323)))))) (.fork (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (.fork (leaf 133602810945699) (leaf 133602810945683))))) (.fork (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 1482805) (leaf 31339638579221))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 1499191))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730988573316399126) (leaf 101717107859607))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))))) (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 31339638497305) (leaf 66524279119913))) (.fork (.fork (leaf 66524279119897) (leaf 66524279021593)) (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 136901614280857)) (.fork (leaf 136902151184537) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554))) (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 33539064438813) (.fork (leaf 33538661785629) (leaf 1564735))))) (.fork (.fork (.fork (leaf 69823216705591) (leaf 34638576082975)) (.fork (leaf 69823216705583) (leaf 69823216705567))) (.fork (.fork (leaf 69823216672815) (leaf 69823216607263)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))))) (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117023)) (.fork (leaf 105015642808479) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224))))) (.fork (.fork (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55531042054213)))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 97926681115941660810297348)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (.fork (leaf 8412670172896167502018) (leaf 7822338331541218279556)) (.fork (leaf 8412670172895966150788) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 5839069255) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 14430101703)))))) (.fork (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 119310502125765))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 44535388921869) (.fork (leaf 59928551710789) (leaf 42336231399437)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843418185)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 132505178579145) (.fork (leaf 123709085556881) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072))) (.fork (.fork (leaf 8855446076609906966672) (leaf 63227757764691)) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605361361107)))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843))))) (.fork (.fork (.fork (leaf 121510599237781) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 122610110881991) (leaf 119311441649815)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526963769431) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (.fork (leaf 123709622509781) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 1794139)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555816989))))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 51132995575837))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709)))))) (.fork (.fork (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451415) (.fork (leaf 69825364451359) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195679)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612319) (leaf 9371954918371161194702)) (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332690018385) (leaf 53332690018337)) (.fork (leaf 53332689952801) (leaf 53332555800657))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))) (.fork (.fork (.fork (leaf 123709890961569) (leaf 123709890896033)) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392))) (.fork (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63228831637603)))))) (.fork (.fork (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069))))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132901) (leaf 130307497435301)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (.fork (leaf 128108608643271) (leaf 131407277777095))))) (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 66527500754985) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 136904835916005) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 131407411765419))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (.fork (leaf 62129722712109) (leaf 59930565189677))))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 62129722466349) (leaf 59930162339885))) (.fork (.fork (leaf 139104396091627) (leaf 139104127639781)) (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 139104396091621)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))))) (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (.fork (leaf 69826572574823) (leaf 69826572574767)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 132507192090799) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946225)) (.fork (leaf 70926084186217) (leaf 62129722695761))) (.fork (.fork (leaf 62129722499121) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (leaf 132507057856689))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))))) (.fork (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576229)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))))) (.fork (.fork (.fork (leaf 66528440377399) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421687) (leaf 135805995376823)))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 69827243696187)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023743073) (leaf 70926621089889)) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3178765)) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3375377))))) (.fork (.fork (.fork (leaf 3408145) (leaf 3440913)) (.fork (leaf 3457297) (leaf 3490065))) (.fork (.fork (leaf 3358995) (leaf 3162391)) (.fork (leaf 3211543) (.fork (leaf 3227927) (leaf 3326231)))))) (.fork (.fork (.fork (.fork (leaf 3375385) (leaf 3408153)) (.fork (leaf 3424537) (leaf 3473689))) (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3375389) (.fork (leaf 3391773) (leaf 3440925))))) (.fork (.fork (.fork (leaf 3473693) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))) (.fork (.fork (leaf 3408159) (leaf 3440927)) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3391779)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3309863) (leaf 3375401))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (.fork (leaf 3506473) (leaf 3522857))))) (.fork (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (.fork (leaf 3522861) (leaf 3359023)))))) (.fork (.fork (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (leaf 3522871))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (.fork (leaf 3473723) (leaf 3506491)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3293509) (.fork (leaf 3342661) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3342667) (.fork (leaf 3391821) (leaf 3457357)))))) (.fork (.fork (.fork (.fork (leaf 3178833) (leaf 3244369)) (.fork (leaf 3293521) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3473749)) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3359063))))) (.fork (.fork (.fork (leaf 3539287) (leaf 3359067)) (.fork (leaf 3539291) (leaf 3211615))) (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3473761)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3506533) (.fork (leaf 3539301) (leaf 3457383))))) (.fork (.fork (.fork (leaf 3457387) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (.fork (leaf 3539313) (leaf 3252619)))))) (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3416479) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023)))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9664782352))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11543085063))))) (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 12482723847)) (.fork (leaf 12483354682) (.fork (leaf 1695751) (leaf 1105999)))))) (.fork (.fork (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (.fork (leaf 16643981319) (leaf 16644104312))))) (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11543085067)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12080734260) (leaf 12482723851)) (.fork (leaf 12483387450) (.fork (leaf 1695755) (leaf 1138767))))) (.fork (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (.fork (leaf 16643981323) (leaf 16644137080)))))) (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (.fork (leaf 94567664025616) (leaf 98965710602256)) (.fork (leaf 102264245534736) (.fork (leaf 9664323600) (leaf 13892714512))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 86871619387416)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 94568603549726))))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 102265185058846) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 136350046027806)))))) (.fork (.fork (.fork (.fork (leaf 138549069316126) (leaf 95669054717996)) (.fork (leaf 98967589650476) (leaf 102266124582956))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 98967723868206) (leaf 102266258800686))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 102266661453876) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 14227767375)))))) (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16643981391)) (.fork (leaf 16644694136) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 125359358771296)))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.upC 3 0 [1, 7, 19] (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 0 [5, 3, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [10, 0, 40] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 10] (by decide)),⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [17, 23, 27] (by decide)),(m.upC 19 0 [17, 23, 3] (by decide))⟩,⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 18, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [23, 30, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [35, 37, 41] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 42, 62] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩,⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 15] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 52 (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 63] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),(m.bitC 10 0 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),(m.bitC 11 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 13 0 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 16 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 19 0 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 4 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 37 1 (by decide)),(m.bitC 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 39 4 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 42 5 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 44 5 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 4 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩,⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,46181904453646,151735020720143,151736094461968,81369497767953,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,362878838411288,433247582588953,433251877556250,50583172648989,182525104853022,332092513292319,340888606314528,393665164447777,340889143185442,393665701318691,464034445496356,94567933251621,94568470122534,367281180872743,376077273894952,499222576205865,376077810765866,499224186818603,23356280876,19596021805,23354118190,27649085487,55572729905,57720213554,62015180851,57720410164,62015377461,62015639606,62013018167,178140481753145,160547220000826,178140479787067,477242008440892,512426380529725,442056560644158,477244156055615,512428528144448,459649820430401,512430675628098,477242006474819,512426378563652,398961164933269543421546566,55572860999,58794086472,63089053769,55033827402,58794152011,63089119308,63089512525,63086891086,34536232497912903700560,178141555494993,178141553659986,239714206650451,169343313154132,486040249208917,521224621297750,486039175204951,521223547293784,450852653797465,521227842523226,486039173369947,521223545458780,21745864798,25503961184,29798928482,21206896740,56109797478,59867893864,64162861162,55570829420,32174977212080062009453,208930563919982,490440443531375,477245765030000,490439906529393,472846644777074,490439904563315,490441517404276,486042933760117,486042931925110,490440978436215,552013629591672,34536448719079703908473,230925091967098,244119231500411,512434434576508,525629111111805,543221297156222,512434432610431,525628574109824,543222907768961,525628572143746,525630184984707,525629646016644,31947657349,33021399174,31410196615,31409672328,31408623753,33021464714,31947067531,31946543244,31945494669,33020809358,33020285071,33019236496,26577834129,26576785554,22281818259,66311590036,67385331861,65774129302,65773605015,65772556440,67385397401,66311000218,66310475931,66309427356,67384742045,67384217758,67383169183,60941766816,60940718241,56645750946,302267762492004626020765859,266113224183972,266113223659685,266113222611110,257312835670183,257312834621608,257308539654313,556419732115626,547622564827307,547622564303020,547622563254445,556418657849518,556418657325231,556418656276656,538822176313521,538822175264946,538817880297651,279308438048948,266113761120437,266113760596150,266113759547575,279307900653752,279307900129465,279307899080890,547623101763771,547623101239484,547623100190909,560817239724222,543220758712511,543216463745216,279308974526657,279308974002370,279308972953795,270508584964292,270504289996997,560818852565190,556420268658887,556420268134600,560818315169993,560818314645706,4107749085576597708,30507002302834934255472677865918669,379611858025047785011482831,3723878398533908715133967536337,33946116849130403926228,295012731564574974149791958,218841106616742743149580505,27451673835331179581660,295005647204103767823323359,3367337155829698736959615799525,1851340786573205404646491160354512563736806,30506011840789485172599468301488359,311907879299243541086212329,23909610725211147210986,2416152812,4026765550,6174249199,10469216496,36780085490,38390698228,40538181878,44833149176,3490025722,4026896636,7248122110,11543089408,37853958402,38390829316,41612054790,45907022088,129756600832265,116561923903754,116561923379467,129757137703180,120959970414861,129756063437070,129756062912783,402469848453392,398071264547089,398071264022802,402469311058195,402469310533908,391704363136410020340699413,391706724319651455163306262,391706724463766643239162135,33650680691584670011672,31289353326164871090457,33650680691583862575386,394124871286943072905269531,33945864629959086248220,191337842970909,200133935993118,186939257491743,481643276636448,468448598135073,226526510551330,235322603573539,222127925072164,508035851194661,516831944216870,503637265715495,516831405248809,2357267556681259372349974155562,101210296620,696978714916347683765328088780951430402353,2476167837747515523381427867954,110874169651,379619974628471217820340533,305892768649057683332469047,257527913381994995692802361,276870726549865660946780475,111947714876,110337102141,111947911486,102821105983,110876397888,3733767402735228284338795843905,658865096222756303902982649870322852565315,20203726429766389912307142815322441,114094936394,29856974723800339790458176694391115,25475964284228668315065503156441422,461828554846805744978694480,473913975381508598435877201,494455678061052546466845011,24339961177120203982164849943744852,3644784427818549221701916823893,22068380863841420033864592079065430,2535607095586705494856107430231,2060145022143449308805405741400,113021456729,82956423514,116241895771,1911609144309572047241520648540,102822875485,696982703006230876627884922821027457634657,1911606725867492890238977347939,3050424500902124420003460845926,301056917940763964056211819,24989077512599129068293972283920748,110339068269,3793203039553154290014651683182,85080409585215455019622469322819801461,5709682305685905030576451060872606052309700982,36750364204313750999416,20771653705709708026163038458679673,85080409585223917500413821525277938042,278084965896596592349352316,19797493857452180194914308276294014,31288614639056880046464,2941442254491758925938220601731,3050355591687630447788254073222,102823137672,85080896402689045516132031130746425741,84567363983,116242747792,113023685009,110874038674,2436495720376259463441191375251,297423793991242605182685588,309521760167592166357209493,28042366043830084112791,229723062631056051436032408,113021522330,478750269027835068952154523,3819501137640591774,112486027680,101211738529,37783490022612003590564,2198811231504886504404969623973,113022505382,27747218134252147839400,2535609513438380717716632736169,37783417958417406103980,309521760131528172886528429,3783299521305122794240196153774,2535592580064073812629827588528,24501764877506079494713451443851699,470287788290532664729211317,105505984950,20771653705709708188292620749050297,67797605706495997883648211980384342461,309522645683378482929439167,84567036353,3119739471842978618173023195586,664302963572076130396118206641637491347907,3070244840157428127491185906116,2139382857244862184151906390470,28485214002356463538632,20771653687573164220604610439745994,105503625675,309521760131563359674536396,24015571433298488652639064568369613,233350725533615477018628559,24015492190628864552925920927945168,302266581756288517379789265,309521760167618521347166675,105505788372,3723877189608053071708579172822,309521760077451992008266201,170161387157184808187556202357419348446,111948763615,301056475002715806500065761,2535602251470738833650763174370,20771653687573016646671820025696744,84411008364206417289128929221346529770,3050424501049752422387882791403,37783526058004213338605,111412810222,2535534550886862543083012657647,19797493857452180357032899745354226,81345679860,2535534550296548722723844035061,284130628156466261864092150,25475964356764217491936660864537080,25151445801896717317554086385226233,82956292602,3525797111177821447951515521531,301050276302176920407773692,114095002109,102820712959]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4604299490740891779610038739341057068266512555624169805158056228992524055013672167691593630872131242891519046529642527882875630344525896173665912162060882147197445257728350176469700350687266294988694761375994797564221995423537234102284236654279998582896609350715366765219509470071069898058748791453209749813122222732478152808354227409710925603179242660964787576779694025215082081436070764592632622248180735047105555885429285168645784860577841761552512373691891284530519551574953192463395825892912594818426230122835445145147574022345936655176127410831715600287850919994761194584493419783989661644523828338193449047053686516206498898219183373874984518428470559896681013536177819077032271447054548481828758385106952641516670901556801234232760958588741503000118251107831074540439519190883686809775046441499345486718219113988886749149341227064672608092975112569665607406260314141557047117818059876288951182717838476280989661648394317666641978941827115323851565228434891885437594694687781781650115829753380368569277112820564071406795168046441631043667781916528642564929329456039459076369468289442333400165751311402197341540291987653318718801756554942702337943693458705162281053150081673336031471440940047768838523163134471729432727825962533339135806898236820415260550283496451946523599616517918588804210066984868864025906656189891004766781559126373612532023493030416966714984580031307755008232167141504367208148317724200934673015281703338629412893193659208036380732959956562251829182552872582916754454277924070771407145200319889267943646220192700116085181045999686825014868711380191158639048207185333303224542606114176386150988743946740605159426701109269123331569062391877253370560733841814476383563559836134949334566194235676983420154658554747305567929386153155493520103029166858098109128859152011435577453622943229778372751483226815565009828935664030501035276180780844303253627005808862522543924200940473346593084824485780653335146962400582709634142735636300890552600820873973497723494424991243462217867855102696689054031576787176312726319663849631957457657077487058352514644518732206222173802905095758227038633027858676060564820311759087858020283183914955241058207042458458736872157974663473157000785550962281048638495657581736839461970641384157906535869453086694123714194530162210790128585272500823932383566249024837573907417480257208734217325809268074587182814105379439152584137410334704069546328142579488709647978649787329024056948117780657145053111219345992850934509463053856010336658809160169225138349376017166070443157702770760964538588676761303165557509167544101036843309140198364109070490746130164865523862270439567643204980468217652006629004170747490979957907909429334246142964606517951747333933120607937395458318899242351465630956741491977148670829803503301449714304992553072240677977416343412149609165699410017226033862377876587500643235032062333367435729075303156863704399235747243509692453846683977807596085092636858123900767351015424089380092967972299872970460222179956696170971223347545516034709005151912882837750006526408002581135887829258020553139559084160584127170173184505415995871644315054701036237514615566258557232942423337229782789933980738445611666762051262355046874492067960487709706103333208359015980994070060855915606135566745687332538700557094821232711157829059678931683704425292283632503905774445202890591779912481621424031838825833707239328266208192124020632401314749744951418607663505082635966701195811797243987128696767486123044638021459827978178394432929725869056223349636809683898921970601957377935710643099437048182738566688284063386442508604241384995359924723478693978744863537130602236114965433726090935844697417553525081249663403345109818268202559038288894605132314255392857487550508760898845907297894092718954312677782562056946443493435420535169139508459062921305713049009403080410257466711966003419212965863037943031886906099617957806971220778935065374743629951197558251935217219656630582604760021533883889467233938912001105195852384557832778113800274489650403819964004214321482456913147215134846235272408317206697356738837301356321164099682216706857263674767758356167680676516010098144636209312726091847519248062121185526605468659605656860144727537315216938637621883871498225146391473551766002614675553032013619738981767417762976999173334086522681625378040741625858)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2941500292524776632087035253250,99062419972,295012731672674566863458821,3723878399419406515654096589318,1881880445346907620353327534599,101211345416,1881881656486534708601947722251,3050428136091370625695795515916,3525793483219698919138024067597,2436495720376259463441191571982,2466273982050450724810612576783,10304078169458791172989369094705680,37634654943360616010259,114094805524,101209903637,309521760131528172617110039,302266581756288516842918424,3050406367162458202950262493722,691534197451538212190534726467527252087326,33650104160455031427616,36602664210315653419555,24339961175909654795021939850646053,23204007592449161808782309384983079,25475914766626949163754738743677481,101212262954,30506001937269466253650626960069164,1911597051065744082589133181488,29856974740725743986936139547644465,3793203039553154298817187156530,696982703330798953933988280747377105998390,691534861659828491453551531119000725000765,309521759789234812412006977,3109780340941191454815375233602,28558900509164714133691707377095235,99062551108,356638134624984820550341190,24989077542822864908519858592584263,70456386216624323759461067773664432715,23041728506159402222755218484400716,309521760131547963826410061,111946928718,372358007887384040822149712,115170382417,461828554846790351815905875,3367340786149004507199608328788,3050356800613450062417428124245,36749823774544871690839,30992789678531565930422283925426777,3783298311641415349487571767898,30992789678531565930457468298039902,116242420319,30506011840789780536677421177148001,2436528362258832773967503987299,479948568225676996370371173,70452816175774495827795735522111001192,24989077512599129068293976579412585,479958604479581744309408363,70457359891139638563532955323616924270,115168023151,309522350517465511801361011,696982703006230821012279327862065770959485,24339961175909507221069350174233214,116242682495,25475914766627096899847914417197734,25475964356764217491943257934303911,1938453072505124126963317885607733932200616,766335835140153045183248653246345865318247286046626504,28558900509164714169720504127623883,10304662541229516724192954207572690,84567102164,308312981777792938081489621,461828407164757958756635354,2535602251470738844647758500571,1257893376615039338133994246881,30506011848043778176258149627237090,22716853402797709424417319644861156,22717170333583424789525594194350821,3783299521304960605267365434087,2079943417378112939908844408540075956081385,2535602251470738844647759024874,2416735828444972180940004954859,19797899912666431536179420566295276,2535607095586705494845100036845,295005647204108173386584814,114097165039,4209150892753042071183292895984,31073919316944844212372974356173554,2535573239317157325638770266871,3733780710070000138491606799096,257528946778035864895001340,115168154365,3119720129029576518541408604927,2047375332365407694500056957029573159162624,2535602259293131190784249074452,2416716485631858346873209000725,93547211888886606232150112542936786171995898123053,2535607095586705468456820970286,195868859424670205243167545,3723877189608053071699988222778,101209379643,2773151319101256880726643184444,2535573237251068093547833955133,2535573237251068093547833955134,75641318843213851587345941403969497370425465672548,3723878398533908723922275439463,2535607091896960308367111754604,3723878398533908688737902826480,30506843840465276628724332018570225,75733233057093987379286671597864821901021577947340684544349175,1230280397042310548522018858826027708875266580435342335]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6401822217628668281130582639163865499436163253671649930553094634049787578468200976495113513138621696871120199411534785164487117812055515766450877193986053014227558613090231690569552636616519226710762930507431813561865351068552292256352145067180929623077006997687529555066078591720415142508462415723517498336784695619402614249905603363980345217205913771516155248122942759403256240308048227189323518416060810139239118889444778333092217890287392806345141683814286569248176187117838453248747674659462154146398326413931804792902663895980312804671482442038191004795272302673841362108902062177781682314407819993441751323667340055251340519331696227758473794242363806582610200560657053585984009322969986049822935119963593306024985952926970567582065251704761348781159554244049725382237782234296762573367186933630183966138120508877041693391500927131742008284944068486029926303226896610342822542341285714172549998125569432854663833889114257969790587756002311177267579481967830681298080830505828642768397160017058790213185722062180180569381010194141369740442464087316283162947202239034730465370601721163814663825181634094114023448436804035119895290550653975778245559146407606111781222154354202593752922047819341288298443226343215295007074178922042132463675392222212729518399975988630572139876519874405474221621554407480150726367760637062067880592149361060301853272504054070100231180771128535643839654432070162422927803385106941292591593267329416010786219445005699731594710750069615391430271521636025946144300110165107875835319739696540160904551545426588611155846057695134501656032925469755287372860133462967368284464085450243890735238589855126253141726177640883119979246003292812660450338307529114270503469046527394324169960790822819104745681877539702695399528129909173127088883136446463170154955765583884371470121389786222339183603570442447044011684233094154044044529211001740667118278054569973457483331764717311301184417570146317731823250266993361892107509109254298420589061319042897070897914957723186883121749075515599656491720107329714714942313445429236671939104978680653982223391610200911415014601400292700992585127918235483824003238791295539723037497796352545285820972275808230562939524209967428715552659584862455490141699461562129400683925710509368771357051122914896809134620931592168310152150432547624804772067283643562362138544485365919828672618953360260425353408254403954454786051094374169026691885115586464137752162570362428290162577566675500691522992304672597259717459351258560122589156679780503710774804415003517539237822154175682088318903970839508175076729889450584497438335194704440723216403413574807809447393392988581684445501576252524569490827058560503512772773484388475738029455476468619229560612161518137232138298167289894979531151251471207609506373182518605551823102310419617245594237176507043240909747450622765149401897097596398368693438287734818209410566267033353816097560362215375042600684711422828388230583503572857333335202095759493565479307000591867601600760267357568632179634261185768746483745860713042292016442954432237636889824630457110413853322635012525510214402402185492976445179221802637152626990032749136108759713727864429767075252612210993763299939785012378801759328448504660166011457169133422)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309522350373275547270026249,116242879522,25475914766626949163759140548285476,257528946796050270118876200,766323411751787643030761265568146626313704259470660712,295006385145928715806053482,2535534550886808506484554241131,1911609144309554043844301952108,3733780710070000138483015849069,29856974740725743914825768682165359,3109858921414614335080339772528,3109858930269051490465220039839,28558900509164714169729300489082026,2535534551182082505856134976684,30550943060884408407222,258733444820560478214493367,2377126585694969509073384543436,309522055369566930322855122,20771693325837365504181198795838675,76938436590288230085943143167120981059838933321359338454816025,766335835140153045183248653245136939498632656871920922,22717170333583424735482398665905435,309522350481443313730589980,2466271564641623431916009690398,766323411751787643030923673447346955302829586096493856,766323411751787643030923673447346955302829586096493858,82955506985,93547390322076766979572300086356315195553942345031,170161711725250023999448101722733057356,421299991166081416389011814404487178439632162995698447488346133890,421299991999800896622100986350067004114249703118232637335325808019,28272963810365759258943338316328442981996570594942241218996736136422790568,13470989573612521290281505942024016437256328619,3451289527632538972038981728067442205336569346869850765454374953981422,1897366487865418626103377296849272354276718595978510517474482990841106225815262719]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 718086373795230057049782190175390740815927292209919305340318439020028927235507947295978158426197856785854972198372413664154240635960482421172859002727746774782653208238422538958558801526614591282177743135154109488025983278220427036629575652376074476732752891412914201628630206207959596804625232359737640934099775324391299968063890545958937550300510717782380818784981767799066578617297325813262187685126982941000931671250203016033372860224095886794821598179921815155197625702733256284364637054378363719997399310619683149568941748879441206574029906195268431500721173382527548761540732349023241194521467211028683253527242361988787413214920069037090899562445458735261351659376463292986044619265177421360030452459701367328393569241804092871357283093869374486202409566691511425655348133678806092011706077884458548963007532748796743955712267365359574490707464427297059076324819423882210755417187428318360537311079215974240966173062855902279332552033540043629197202146200741164825445718315262308734626685621707656250166757668017691863541676473266496227539531069778321058592429728081301634180164860370886818254790199072991879678401364100725832056243220873164928720127193152972286940367630331775896005302414964151549457202174594272569446956725077693548638452205848699279658287414299423058467900357668929276710464753063927426677705709578264750311415326883208508405669907575368569537489608163569497448721947882015592010566970156709121738588894830376468549584335895880574390062307035615452710250878787074734756732300341395844969128188093698414631902837938727977438231116805918155203551991246110557336745339824632974687871121543104235378989986913990514872880474220808544141219522196607803745523837120694514324662731376041862291452699643514190796557464319623805304247373870272620002088416333902769909745267102964926323603030847150803408015778366266933554643939604200029167632806075275820752593941750518789742172351929686472985011465307787561811657334138532779912857102540961811908624410331372705758671661035104609614576948814704715288314792013568302187742968860247426708379111693867386398802572273022225331685505328863578779742739117986166760365982343976293551526337495538919185693939062853082182854842688579353449106489840141293733841076448598458942580047133793789467918240864493629504786113002897438817768780189663483072701470631605176156461282281847251133720988742764680064386381229421083298929678418811709205664791692519817115847015105281067079323589034078032132115007289458023505595386590846006251729647191032677715106902216016947856911394496547695458915928261651420015426834661230294989014843944605108282837371199574440458346502873646601111545538389265432134083943205187398847249652980429149886504109119302166811181569470023999652117450262456430691319633054741115301450619938878693354382523315804846516274203819328537262229953315359611323410262313392576964129901330505688963705971273385948684378087400105063875533)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [84566513158,28558900509164714133691705498048223,3783299521305122776637540636386,2436495720376259463445486868195,115169990384,4248750463800889492696113747697,84567299893,3119749143249625618192473397046,379621450313938518376617806,2535602251470702804849449211850,766323411751787643030761265603205917858429470094825426,85080409535686973115830726668577970131,23041728506161468258095874416711636,30506011840789780536692826153064405,84566579158,363895822370057605740304343,77103986340849304360926141043612719066,3367345621852282965716307154907,28883270503974387380156560709916637,4119990187291991602618944329694,3109780340941191465814249510881,111947454434,301050571450086497807177699,36749337333016075900902,3109852885197285618142229108711,4209121870120538982411681273832,305885979580639835958941673,305885979562621034839185386,114094020587,309522350517430315079473132,305894981663805400258058221,113020540910,110873253871,295005647186089369313843184,28558900526089675536221329599469553,2080014525801965717620751525415156205393907,461828554846790343225612276,30506011840789780320504639868671989,249922448552422044946299815446302038009,309522350535497504375314426,2346788590714004670452929667833684768921599]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 275955403851222361133765228036132579818701154664226666665985136573463409358392469225389721863259390425199284428823258915443554970979858516495545273540423304783929662676559060773294299156059625748958590327408370653062251070636102578653327817447545364757633694872355739839007871665499715459616741921555244103581965617270879907732982485203091707511878213749657301123349066550582490633911295621108115118936773561093759221218378942921540777799114580834556621922815585349956720288320948460197744473387161540967601331778454715814137397840899629872912714559709401235131803558838616473756745569963569878405626016317669691441337023594474682882669351640081791838005732501834488940297310239463630356449443753997690096000405244335623514596071441849701423594749532344626474650215860892287318941824949785089645532072195431295430652248581942254778561687770289930513330897048767346932683200494220217225512762067623721999204017929157117447072832255702377491447807243737246485378119070104314892456396431724081359197979227462245271047258327025864309046692024098338879405828583102334167999815688026672226389884181297144230752985219175504314215068152387896066469322978780739246523019196170594651341508776881798483277558130231892666719090023812866364714964285962535295020064549415198822797792205196950762570185192031150458567109852798781376945244432214739916513305016896016082534237621235789067990988679338215294470828679509912009860522004175720078624129168717434144852924191001934801240993060731203472909279590911900784652228310980242994117527891635881648799263895115053902466940126956496647062622074339481616680272737358526117145233446794009583080300007786469422294860890109719310676511884128216838071471577660940370806682349142431680479382697676594829906965042686158845999009134433340329067927015597372083143063827629251475769556419337440210895915471265630549629737683071996034000690808066708553929724235658577755904657272188933715589110940150730674474844568643968659888382216811068132782439022578852553279851385142166386091675889313989246227071580125961017256966489705788542774857389879666323458819380400452976010650668944187906844038554521094434889822442428862966914938412899266061031654412539626884871388559689467176865447378731367823977550453484196499469409498737217768517635081968936789897247461975198130451962129180686608162548430795692787980484190107368354369070568704079815114464502485183388439753217471487455009656231200270836981227071004347939195607424983587205684087655219873968127401498851950590439002165526646792301193538118504587417005828938460306145753133231529014808941507543605409501095430021160397793441326528612993016865072233484708268155828452009095464900983397309467505881025615530051992894136228871959002873671676294102279490467586498698585047110207885424809529668732771627354115350195251011960458918100731378555481319578972912007623127963880501919178033530348173791956166655314290565965470073591465151502644807705478805434857570984)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1328613907380509462449221802106374469064706,24015403004543193405155310282774533,3723878399419406482655862364166,372366714822651027402135560,2466199027616526871086307973130,295005647150053944082470924,116241766413,29856974740725743914863152077510670,85080896313544063617944993504364599312,309522350535497500080347153,3451289533056641495266626564077253317721817756187591647397022274590740,34831632655246777522198,3050424501049698372594478258200,111949289497,2466271563903663596975080740890,3733767407458171298338078070815,189424401348636873194902144500269455397,691534197289090745499707799550777822418987,658865096222756303902391921652823510095917,658865096222756314780510634852445407811632,489630011036498777707059250,3783299521305122770042350180406,70456386216624325530816945786311743546,2228553225847625515833628432444,224883520231807468547512381,454574999821002989960435776,379620269776376397172643906,36602447773617727248452,304682955638110932312692805,3783299521304906568672933288006,116241963080,3723878398533872701733869459529,29938104371886057809117016161917008,696978714916565614411619260651752140183635,114096773205,19959772940113096557003625862895703,23909826915584906827865,297423793991242611088889946,29856974733472189105270564448540765,1065678039078857287007594720008810947028783441850046559,33649779844097590302817,85080409535713575534448343484636207202,36601258895891119216740,23909718829193849739366,34684040540910610684009,231612230407372662117641269598149115418934408900246775670825942394083895842924,33059484033738884520046,1897367392932827565415781437571012846785911445607936403627721843281222912833394802,37192743608169986168953,23909772878986988361850,32321614270791040505980,3783299521305050712447506159741,256314707179050564649097342,37191554706249824999552,102822353026,3793203037191682791817545259139,32026394321216353147013,3486301506421700763513728800902,295012731564574974148909194,30506011840789780320504635842140299,30506011840789780536690616122513548,33060384698677232179342,1911609144309572045044376443025,2416724951802412891149093476498,3451282950234845048733413358202835631750542187763966955577537446451347,468280382616925646485327670351186534471829,3451291176351585448823750880764725973927087325117482344265210991122583,3451291179766843771252462333185241222476233927108500830928362862975128,3451291179766843759266321807006830648938401823500804511081022985509018,421299188677877386962481954584964795847648884115821409307380848795,421295371390864626283388225211788255251104644933016918661455059100,3451268139488429498184654125990092161992883057020038128158127248283805,3451282950837741117332470346785336871677774285370228219073649376663710,3451291176552575315979688455945226865583798905135061325983276891805855,28272909951363928014548271888070954176348849525262848603181654529513789600,3451241808402380914283924344834894851344750274181522359151207589517473,3451268139488429498182096275106420065779268052030983105922931813685410,3451251683036883544183137799145743707826820666896188453359275714975907,28272909926677743480136319066934015243099196984518126207289227101116209316,421299188236557582212698261337055106933346077552739861666527615141,28272909951363928235206675858319913422256941691942535814478494842494032038,3451282950234845108598347389542607107939478912658199674238292963793064,3644650234838908650420291541162,188758245818256041771140290495912908972,32174472690159777061037,30108185147923100735662,32174472685761461819567,27451601799733551110320,34535655966782998517937,33945143970446965807282,34535655962384952006835,29517817271173190391988,31583672463447323908277,29517817271175069604022,24795162540335207422135,29517817253581004347576,25385530408289024743609,30107896891158669957306,30108185147923906336955,31436639013189729228988,360275538129070279925766333,336094070185619924984600766,336094070185633119124134079,355439244482743809409620160,423138205676134613663029441,28272909956299839011164553017180826474854330836099491442959599409560459459,309522350535479910311270596,406213243949297436000262341,324003336069786156507732166,372364058473490014717515975,379621450313938522672109768,301051014243997462827768009,297422908529495076428683466,3070244848864345375677988149451,1257819624170995367112986007756,3723878398533908715125376587981,3723878398533908730530352502990,84415795567524424396280674722102876367,615297653276973453119082750339033361291475,454574852247050402700892373,493256788495342665231177942,493257378863210619048630487,4278463442890525758129441544408,4278468278593876283036271450329,4090253029095270880087980480731,4090296556919147956344774662365,4090301392622498481251604568287,4209126711137056274081923864801,4209138803052015969734732486883,4209143638755366494641562392805,115167762662,115168221415,4129886453165805148516367046889,4129898548622791936488379914475,113023031532,116242487533,104430541038,475112864947218479671548144,475123491568991181428037874,106578024691,106579532021,108727408886,109799250167,421296174957978443015355897884474560156200693018822042489684138232,421296174957978443015355897884474560156191021612265125456286488825,421296174957978443015355897884474560156174096650790520647840602362,421296174957978443015355897884474560225526544144622952513209800955,421296174957978443015355897884474560156166842652952658387262609660,421296174957978443015355897884474560156183768057347437681238251773,421296174957978443015355897884474560156186185908986666939587664126,421296174957978443015355897884474803663959389536083250876190202111,421296174957978443015355897884474560156166842652952658387262478592,421296174957978443015355897884474560156176514502429749906190014721,421296174957978443015355897884474560156166842652952741953368135938,3451258265255759405181795515469619585457148996453403346899338842249476,3451258267264775272433223171057909369818729080847150046275306672527621,3451258265255955597537562201300054353077669398012768905055901630503174,3451258265255759405181795515469615596799487138486733058611301285632263,421296174957978443015355897884474560156166842652952695773879769352,3451258265255759405181795515469623573141136351201022058333713822816521,3451281305533781302512056047282936741981670791040921287859865048226058,421299790960938792399441487690389034592735683835984337880883304715,3451258265255759405181795515469618256229153211537530443087880515393804,3451258265255759405181795515469615596799566366649247322948894829844749,30255578934535570725134,34682797512225863112975,4863988760683452690,51426750325299057082987050134376700220805237797484377039345941,51426750325299057082954376380849933084660404556237657563109656,51426750325299057082987050134214322101732253037586408713132315,32470161148247404026141,454574852247070182097590559,295012731564541987458783520,499305107572811463172528417,3451190793542450181110414661250845771613167171974488105428215692957989,421295371390864626283388225211788255360069964758161904694421526826,3070237586602510439716138195243,285340734711818994744170796,3451222059133424610527146674767570197100255183508642323855612989839662,28272963854800810794438690074744460598579579990637190616022399512868722991,2060145022143449308805405612336,30506962616218127946426125511301426,2416735833167861145145346496819,20447046011897116604632826269276473,308312981777792936201656634,1897349295007227534659548546582150592762321552264909983756746430029187568491829563,37192960029468036307261,3070293205454462146271476521278,231610021605867615746832209471214521974622644230263414019288537104680689244480,295011698492852656843921730,32174472685761461918019,231610021363186954914495672192396449878169320381874350994610917426041990322501,99064256838,85080896313483610685307660605618067784,2416739461273719753907621894475,229723062631075843718977868,35569592490168375712078,80271874385,3451190793542450181109683910432180320154065329558129963913989680175445,421300393979502268442018512748174186043368966384343456991975217495,2773168248785530329362929949016,2436525944407211570107343935833,295012731564508993519982939,1897363773767471243408753008690093232873204119409035640330256293731238450373237085,85080896313483610685307660605617281376,3451282950235041280000199636331233682283540301845493369867331856931170,94767061347,85080896313483610685307660606423374180,411048357058066173695498598,26566049920812311681384,373576969906822835255122281,304675872088272261455190378,2535592580064181918812093323627,277153449070441320806481346283101100400,91546622323,5709649634589860699391478786239914146945472888,2535573237251068093547833760121,2535573237251068093547565324666,3367337156862788462685952022907,2047364697973484414159784232609026472024445,77103986340849304360926145442464536958,3723869935315049452601081600383,1257869190129599562512445380993,10304612958346393861710747389565316,84415389364680805606876328701983332742,696978715322273223973710376501422668945800,28883300214535773545715035251448201,212794558696989165732796810,24015403004543045831202720606361995,3723878398533656513547049146764,277153449228916991009379161167478528398,2228549600398350246456219408783,24015571418791378763220315990956433,24339961177118137820708011818654099,71783180135054858235495241966531975575,3451268138082358709455479784007203234980750774824055486362988082796952,304682365432396758633716121,29856974723800044570495395517995418,24989077562165678022353925388540315,2535534550296548722721964988829,279289906678997778231400863,392916535835196397548018080,28272154980699751883674475837086450696114114660837483432171388896300407203,421287938664849875624097583539539013641690362117600300338303113638,36601637270827585771944,37191933081186291554730,2971262829455368706821523380651,549962108708018707482251286044621739858348,80427868072397680304756257846635305392,5174273840196140618334971227265175119138003377,277153449228916991009307096971806906805,82955770294,339717010757789053105084855,33649959783549092665785,84415795567524424396280668124764608955,27585225980556892053241344731945404,84415795537818699746357208496049625536,37783490024808610929090,10304672454428764718536550725425603,2535534551181992440460926032324,80426732138609165279380033112810232267,10304612989778907893548874961164749,4209129124560900398920000543182,1257893376615039338133994117583,32616654085183168977360,658865095573719212305854200108931993082324,309522350535433726526888405,305890702469599640033040854,9898816217095866442381053704083929,309522645737421678457887194,3060328028448395935792596392412,231612119898528242028041749092306621223563919445648274038497407580791542553053,2535534550886862565077272664543,5665048142198713684233763371006647496075975148,3793181271361012626553894803949,2357271184491735884367112215022,84415876746691321939933853713387919856,231612119925502999040094140657963690573684406717161558100429506025161271187954,3109858921414632362678089488883,28272734668921848197889063529742216111537552862698322456946298102156794358,28272734673861174011430134889189322092871201412200943909086157579664398841,7553024106797208068991250214271067637046718848810766965244,3050424501049698372588841572862,22717170333585195676965467746671103]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 17584901944287698875664133213468572278664554540617392099832301355829662813236865796015380933268912851865820131714292687537185357124328980875292683447931438505743695092134870821828200463694073362406499076167086005420412644201263251950823322069434837083426799658456840024812088841556015443608987452566292612427922059056739619471132504339391640174226788148825776633118562877844057759721568664411956491728060778554165449810740750546441582182559172822219455577731173312879542386411485503642101216789516567931771616416538096493086414308457768647012218115859994125724423948999632985827441020953203859386627710409870144475685498217661496887794414869270446058831307249839360873970104739185536896968845797129378346529576964882908370867966844481724677800636843522170293872840651203498599623652709336068198195893997707799356053612954069814147920984450736342532327554698682706477627724710158165333064911597934624561238244779044912856049084295335802089036212079874070584788043032422448696424076727860598042632479437031136570732055722253819303388801022088580935450379336741624515777002561643472492324532385404808124432128002644537013529265245043069493024860124537302029273733643827813056094521673878814481291330147600634416260448558216508677354269246522772090483560045252297172057785449231118557265592870571082341431089199490272690463089479451943502810431196601457090919546714698599496173513906526355735006453859691423018277406267365945762444844501189070466956763010311466764862458646347735838497701136260032617963374884633407700625237329494012267024266136411453601729693659349719947539234535408926081122711522095892986802334909891590513440683649535600619139130913880362456295644377902450172827616067375359483935319581601953082316039901552810156816943309672071028890222079519718977090256915385135438318821741063830275170162619038075852520771240364655776637666065639868661011637310014268725627829552066127454844657636802060189410834292043296498446370869305679929190007547553806761743689679800977209677584669388542788970413691445209884850932177898856334912398513491334881496033015523081350518884173584865499811390877506210613719133570030256677624557495699331526903345342383628738815855990306114929486177731894900716128230322738379012600358156762574304091716283200465928986853029914975698342186947057892402443151407830657540733216477021234338462125789298466677467337736796704150492309034557747427568263998403565477521551123867555478201552205263571533414070883522551637581278635180280120853032944268134798219770867442542647021701273410289629001976744361570360332803555561344478423209518850533170333791121221497021989047520807497205721019153300983676359680354399029058182042671758976230071387836222924332951202381791391567225723469523015055225142372112921239864302426048323761003171137840478542414064513929809223913253186581499854769734670067436010518652995670246589137962674539884382548283905846094463560813479256064245996019710445502086257013112127705006054640452933716834455502531198790107277481571383620390528355812943987024009342161011407368653572005548832365998083508459911540257248288327319381423365301842329238438269121435167470058035780646421910412791269693409486025882589009578003041665069374238811699217824059180416480979039020424670452987893420605370838029425332720934989728545861972588377685495132805549165133537881362683911870877956687964110076861103565212876494263937065772825222173257879734640930375444975949563456598650012780719478062725344404532960382954381004135655242034410447910794823759698316399760941741375429712440649473317753317203731988947923009469419631226813413860830562769309153189703815723364229834973840252202673670290089170985439842990048705537036573469399106903247300904969121063819288045440154037614975846339438483151518389003928882385584935939014746159192802174676195895889998518023653522308215956684103981808744710408616513164271818740060763400124420054151914316225068305014951627125148464839853888222059246345169602024193924706355755675929315205908088398637604034130648499405)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [357857391305911442713319937,3733781917667456045622029195778,28272653800602990411974536182153906641143993394624283076392246040213756420,28272950379765798892583535637541134862129739788749438328124603728336427525,37045314008291889781255,28272977316672187481830698976635005513066686378365698194379175123653401096,32911838036754411624969,2416724951802412882353000192522,1897358344135595315921971233917174586438459976759373166859013263333871199907125771,309522645467177112707242509,299849025210844260129282574,1350402617231220314772453588674158735268367,275662537807290264305572368,28272882978252621239577952301725724967307350707590313146553949422663670290,20122596786517113258000764537805335,27452052210267646138906,51428074437366787300943067113865089345709441244524233867827740,34831632655242214119966,25714123101295973877070237177899863084182332897270429345061428,85080409585228759254296400410623384120,1897351107351103057571928772482815514465115444962338944357494964627002652336495162,33101942368427631102561061720889915,31731534681601819613756,76513057341,2535573237251032055952574290494,58490900147502390790198005455315540545,22067737067318784428360186361944642,231612230366909710075211061071933441179998553760625093328738544534949886597701,2416720116099134423836301367878,736385646435851453441022134830014390995975022057888333,259947093583189105867266639,3836152894397205858900489783390719197829012048,24015403004543931401038843736169041,309518217906306064357268051,461828554846816746537982549,29856974740725743986936139279145558,2535534551182082510254449924696,123626479682905264308842688850356738650,19311171596153290128352630305921629,2693894148418124077380078541408,380830377250577804051323490,34481304692310739782954165007096420,30506001937269466199600823354563173,29856964820279730287453196325001831,24339961175909212001093382643948136,301058541308287839143500394,28883300220580402643788181124979307,1897367391497196880982428545503873732573297742746373714054234293885488615144725100,3451291176552575324959154515706294395027238517343904198749326435850861,231611678348552996039263284242633389503821992517251588841227177940032336861812,36602375944750834129526,34093618750726335109752,3451190793542450181112606913706842125990472699223562529970893731306105,2535602259293131190786664995452,2535573237251068093545686473341,2535573237251032038360120007294,28272909951365735255853783791438507103521105983042676626896941977164487297,3793161928547610526922280999555,461828407020607583086942852,24988522910625383073479552463051397,4050661917871631396599383661191,24989077562165678022353925388409480,309521760167550372834744970,3423140386208717452,24989127097901136785827552086334093,309521759915285021760068239,32617194547928806300304,85080571794990405781694210867874372245,10304672454430092956116870290119318,3451251684643919668156743491574640734377720889206143046445888300817054,3451282952444777241306076039214233898228674507680182812160261962504868,309521759573011450078993061,10304662541230549831941871387679401,17525824341162468728607610947967660,25556767106472755577960190534163117,309521759789204022328335023,261155133526676654541413041,222466703393909317098969779,31288920883831541242549,233349840089919731243096758,304676020545159103629892280,298631686324746573507533497,3451291179766843771238943220021587354376200239104640634885489153710778,24340010752750362402902629859859132,696982703330798934589699265315005591984829,276870726549892051369925311,2535592586410672580881959852736,3451282953449015376395240159947564619062080252171627741054582368672453,28272963858093627812427681602679214040418559582334888625086369066828864200,28272963854800810794405763538892404029691883661712134108822088012817930953,30506011840789780536712617361971915,224886768498103292825082573,36602447773617727249103,2357317124706043034587751717584,275661652219459536560626385,24989127097901136677734560738089682,1897362868810315001057156949453746002385694908262331231833013416171991086081678037,577178715886279451109385750502753301633751,28485195987994196286168,631635859755516942799583184777927449516763,36749391391605303515868,305893801954896804196719326,32617194543530491058911,3451291176552575303999393936316139903231884866917892831918807223016160,309522350427382521722149601,3451190793542450181108222141153239263029995774432074579222445285087971,2535609513438380704522493205220,3050406367162404153156858976997,1897362869031346128745509879413524963911686336515969176395266073637364751529843430,3050387024349290319090063022823,3050387024349290319090063153897,4209198039530868558936199535338,309521760131563356989201132,23041778062448813709110373809429229,23041728506159402168703226862934767,231610021551931267366957711834417350940131188677630699611963209513266744040178,90473405171,28272963854800810794405763538892404037668062932805775413061912456760040182,186099059372725088610732357153108663031,302264220284781517201021688,28272963859738127861831725198932417359868715742700739806144819745103190778,2099763938661282206735015779070,196734912025631659155565027779706821378,8600751901146032489903186796157700,2228552017807249618943145876229,31288416254140858669830,29856974740725743968868964479965960,362686601186334227162307338,5040545601560716992998840440027482803316923147,615300976753017211059428764651775691266828,275661652363574724636482317,4413800345921788690,170161387176995477069626962895728024342,1897345678823425641050070992566945944864091807038188131397749733302870989930928920,295005647204103770776640281,30993364146790536740119027857890075,30993364137112194099326278708894492,36749301299813494135582,28272909951363927940967532012069252617454312479083172559680583383242414881,309521760131528181208062754,24014927624686742370886763183381284,33797732162838648167209,357850307612056555664677675,37783490022612004641582,658863766021046400477284489219673850256176,67797524626382444011397843746247809842,3367337155682124784364033809204,24015373314535170207209913720806198,3723878398533818623342425709367,27585225986602111447124855753579321,34387757689040325974842,4549842084271745955562990895324377148685491003,2416692306082340262380816702268,33832128924828120125821589575047997,277153205770623905612335743204943076159,2535602259293131190783443770176,24988770503469386293974805406063426,1897362868810382400924226609604154725200741415329854560875992304737026562004523843,1260165177169609706096111527340017896493736958324054853,19797899940475415060339222150617930,3451289536470967940664931346494685793708026758586556445705137892006731,4090256657200949340478120762190,2535573237250959996159244409679,4090301392622498481252409875280,30506011840789780536712614140746577,34481304688683962324103680413309778,8337122987065711436386981301919025555720156362678714112854,233348511491954676949621593,304685907621590059403483994,12489468219446551586240681779738439122672032609,3783299521305122776650427079523,76513319780,2060165573882382757501375748965,4209140012420629508509377403752,11240925961404635795920655647190895207744707472,196735561181581219042491285537764318098,1867669428741949329612927524805194456332170628913291283789563903242856001272683433,1017715208382050300251315152331098527013199878228745136,573443558837442316879100332311588084579692237773775355931786315862204436818194222310679088733212889455615]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3660063498089205396191078287874565083496210056973041007108595949559010647246810769494789090953359257711870323494186648823995440821349589088728471624909476533767325007031605300230443753158191159500628568744933455501384752569822956822169182544883539354550715122838703954944220072051923762492948421766919634483547066682858539808318124522809368342022384844857392984707808906783371483110523968274541523496387352131030774591789092692637776420213473831450149125471555087986565383722129027358666356458582451307309196563161167271940792356770828181687981674361919679616555670520611709780867294385164016318269396134388350805090908998416525126123858208524870322851290209561821086253107764625352188447846236429073242523533749200598982446056482417700088157607393025488199400701968370726900884765616422065006970082369897900176101178279325020792148169503052708675316819276955587044553666937393075494449188378750325878555099231412986697920334074765522794158892573473414018127417225862682929627417672686036089437204447223329495894712021536029316881512069685835667861134496090411231437709870767681373997336083421716835314329932051339096930216948620308281326320905882758647191872415572939103212657317816014521404258244130443489960861283085096029881296366845850507564496955382172906141370250629674974500888537906999427524534257183519691910115252253934878401196711743478011113817358359008423769098026145657720910269720424669990823551172527915959549799854446091617081783397513081277026412179893493140347376226835163100120010207167473581067810654920385511247214344745904249552967567917837259802341358239815955717810439754564553564258125047737450258445658004401128726962323124781772766126886969912479936891136712419597708361015411392723870698220892582524684485928466275617547952962767186934013067027027270483151321258338736196749036867576830695946643862707523538868194027964041076335655765672368139463265125556011490425174396861600663297016213222358966954573906424581652069739277639396485538914948353222167754227336180785754547240919021809149734126883545192215437993304342085297084975887051212207667811143423121632307996325315643477572540155837692665079727363670225360340499807459967541828589782938927387053040174383332946472533562638467418544089320387736306265034994496319821777737475726693842478302817305202615621198092983039748456108533464602114808324357092610106075423186351715313006417463312505487393185218926726524639988689976433383863799257885590583210191903557808959486567083952281452893224488906828853998517486385435469621149365741170506018030906839590735691198033037913980075395426845675987473294077090360886712700240457341534995133777412764866975904930359184594186957643342616237976777750771239655232291594009643414198606362589722366067521163965394124348288347335949584389268206254820213353068501487549269453250908773462954363250832479117923586966862884091562260945301682490916200629553658653527295701975569683345372761584580462752065176427996355422055464425641860791886150719302081293168840909947113745542209196792598471027099105959612280833823097425374842180082179439941104052374823852426843295678500725958802889375485008354410300490267982899466177310976691717977837322751859568603089587796130577874602479895862052012707295479165159924539779715819096386637769841034120899719108576112183110536305599505285910034229961639855181677750577448941366534039350884889815921169045654245018802918271452168103772091911501851035033402855346509759376657572725342964698499953925304674577160036745350484250301967446436335011967604253938105755813251760949038962)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [251485055405562098671295545,421299791304199830601928548824601074495054031342814814488973188154,3050424500459348492647939054652,33797822254624552361022,276871759909884328860097599,299847400960540079474613313,362693684952237913229597765,22717170333583424771511195684871245,9244743501107886287295524361774664081632241755830385646674,5709682301696517132684382637595283649372757080,37192960029470452227162,35422018535405181607004,3060255481682175350000681491550,51426750325299057083014272723567878317222295575690200006696037,3927605124642085990,421295974385000965507414413903309901628716143614082592131156712552,3451190793542450181112972289116174852288099449179331184384085775522923,37783417916627104865388,37783417958408547638381,3451289533659439436258755517447804853174961658723659089835609119693934,3451236871888610849997268023998600063555143870164236513372132904705136,309522645467177113512549489,276876482798848542256012402,3451279660431228178659418005581746889583683851424939034359274247462003,276872497851709278186282101,513811036672437910421019766,3451282952444286779874909570191553062564191920264928274472983879130238,499298908349725261288807551,251485055405562098671164544,3525789856442185959491767671937,2436495720228649453464509324418,2931588307957733810748174933123,2446459694656197445091262078084,3050430545678850488933465332869,4209143639198070324804252408966,1257893376615922043660958735499,28272977339710657649370420537197307347442595323872331103230327583390211212,3525793483957514632296224038029,3723877189607999037300553325710,3050430545678742395942117088399,3723869935610413561351290264720,1049896472307865294177635114129,3783298311641415384663353433234,2268167311384726566704895466643,231611678213728577121920754835174534888748466374679645496080601005216637033620,3723878398533908750318340185237,3050387024349236258299932613782,4090256657200985375872209493145,10304672454429650288379272804375706,8600633083084024112648552952437915,23122858178429835316226752189701276,10304612958345950833597208045690013,23041778053986333224013949181926558,33831970449157917228006705197620383,10385792185696870026159227760057504,33832128924828120053757393903426722,10304395080899036516592431984483492,15091123008167146522075523541245093,10385792185695245956060604315507879,24015492190628864643006710911540392,10385792185695836269885367168310442,85080896363065285472934564519535353003,85080409535713575534448336886492699820,84415795567515960144007297550290394285,80427868112026271033429461185101339822,70456386216586847059251190246918003887,80427705813114802182217774076443368624,696978714186309728532488657483610155031729,500954137036049498684588010755249750547634,128617809089700860333219428829049656055407378111672,124232813523199499542396869181042300533244967460025,1017711554404873293105251045721857102048736365873601722,3138931042638668686165800436755354380098185255366554754235,658865096222756300276205136945853451869373,1198451699891823006217954696384,2773168248785530329362929556673,15543159560588317898536683393784927123887375402838226222124180862827961456346987928773,29856974723800044516414816594992326,2337514925536680037839022496969,2228535088418015971499210841291,1897367391497129448201451187508455696046849859900527636505082854330873474886573261,28485195987986680093907,2535602251470612715264715300095,28272586348074752672156957897842115416668420251688211821866924796367609341,13827496604452296160468356353923163580758826495]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 45459577142045059811314894212755097802053600165735386837203755888367012452687109768131946889963172068182451395415046853663457413461001091337129911418219735835752823376117394710772467902144269865928202550590489404863478211745285091842303190780282991419969517952313442212524703910022728332014464285879585078215281905628435483290588797016377824874961513432262447479051604865458213716973613524771557634684263284616421555648122610612564004800105054131742484766478228849284409879472249714387435056245836565830989810325867112448112919740540422958432200523244993242993031367202934223755089476479131804183635596290746549963579899797062858883763262144041911619180338601255866534465963007575819068991563203015928011243175747265216999622882457223508827959931995538788300140100492666585682040389824857894304264183375074949503028598791412150447666343931282963732584846814222725570795720625042567835045224184078353289981256754835661819547840258041572421674255474654096608454064270419207861578042928794252101714366454138944508678472806597530910940064259731032024481405971889607303554638551395508033204267798822966006956359558138738502287407308618603279135527509531415834295366557572682324981503878178662522819422993553134450073182478620412103595197394154658858199340372065260022747606613448294795563517839400676253116928180917343371698175412996278441616645812807659198871927391072607689517680038199868532912840061228617999697529351104243736484352523721868057959192058395726416366397692861035678064408025258586847456813229606818859453911512483002658750845428268940336123191566989970971005731090885729807945393550949053458374304806436735858911743125046164109080068279506839739996838712399089788951290251332316105684171093652584821455292678920224092730058922955471701675079134712999255241763626869126563449403448777538922717570933946659556170608127057835548083789263694028050247759672498519248587137358549268139108415669647480007670102238959472712321564835099431272100488353897515041665248373897091545231358935780648238443119763365377710968281617461178080836793003273071831528262631740776931806134146784457349457717823201574467563092457294603996940560440943587585987813707956671746130297799515171838134449236685224558445413929734905753477414385705625089012026637933148931982283669035906850118867655326405520843336499489446033706062109857692034800403939133166480795485000470670654698304412235930943370125408975780284735449090229720308956496780233386041561823371177716411502318570852552885307731592917184436509706565559364203396929823915965696656546100537847205089641811138054921066755455723927908143824481670428216922005808550116935631310578954716015642718030502333744366422481148096442532337707583839155295197128572978830287350866968121645133501760954226385610449863411006792673888210885884002533691376964663427070185568931637576920526019582739821105157126606846344239282499824017447713627144248778156329213671315417729733477200769817720257717122664697111350928417905260484235411267978568811643613179158149564614284347300977430679883364137610772558283374211523347595410568061387846009568248234368667669065447011790561407050582928016378530810145160160071858637742624906979011786546394529300782015892588031749473638189980869880413029028)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [229719520423813146037165597,32174472685761461984808,281713808976379604833345066,1842262738935684133750389153324,3109858921414614328486222700077,2080014525801965732132583763304575209905710,461828554846755163417288240,4732914998409410765313405491940431907309776381919142157883,84415795537755828520043395090938601021,84415795537755828520043403888373800510,281713808976377404467912256,3783433712218764044866278071873,204719610611981313057817560680578195010,3070244840157428127491186433603,249913362864823781420832196868781153861,2505874764828293120124231491144,3451243450692669786205695001610045323963372840351397191906856113282633,309521759915322405422931530,430393531643407235837730380,3451289536470967940664931346494677817366377545872267445982725354823246,210375526448060995361054290,34536502762275232357971,28272734695252733526339995137251295677848096890416423296965567652301807190,299847252287462861926735447,372367009952535204732903001,309521760131528175302450779,231611678321553552240810347907071501870452111341017676406648045711431373332064,1065605694123323202886403400936096342299163153603370596,374785747035486605189783142,20527977554524046504172320866475627,1897358344135608800834630622778143279393109467908358396283352659977765811343236718,2535607095586795531661597351536,1822466577016127052733388955249,421295974066170055451865176836592498914310449014516952838693625458,28272424588394347984758287643529880138715944022348767707721660507559468660,268410017024282097609383543,37340209683300512243321,2535609505025620470633996000890,1842265156787323341012868406907,37783489987422799666814,2052706870075767089502581215747750193045123,1897354724970117652763783361691848785515855643357612836179791431157021773833084550,229721881895328943919570567,1101550599175946048341196394358428996023211274939145866,23041778062448813961316353404706443,3050356800170584100455439965836,577748412311867276979902081967458449613633783914602140,4169484819863274087598871453341,309522350535400734466940576,379621450331966117467987617,2436525943521749829174854393506,10304424795087642664599623622663848,24502408684908899866776931010027178,18199259295180862886298241711057086235334221485,85080409585238430070431362307766984370,3733781917667456036819493723827,696978715322243524299593896481140519771829,305885979580635433348996790,231611678213731868733637163844380198155349365703625586913637990833490647490231,3367308141019678070733075488442,160191284663678515975019082395018632892,631635859755516942799583328910709858901693,270826097595949486737202879,1128508728162583775304629438693196298901246081485020866,163513705120849009428325977458597371590,11419337375486687477512401919047351423740780240,4107678716832423634,696978715322273227605948756215245447372499,3819448340680711893,83315049540805688115479985249298545917120479895256,2052668318163444066229437635533237417287389,34481364113432920647118142201962207,275668145167014355499392736,24502408684908899884795727566806753,33832128924828120053757395245604578,20203696714369596246749858442813157,112906711133446840616482313857502608736099880804072,291385954105731089848114923,2535592580064181927614629781228,499305106455786810968022765,28272963854801413396232225594277072036952538245425584011451028885384109807,37549733305516216919355087254947757763032488670834185838087652401700085500,231611678348533247774790419627477358786096091817749168073431460270782628667134,309522350535486504961482497,85080896283817784868445319669868371715,85080896363070128997650544478802845444,3793203037191682791815397777157,3050424501049698372592063323911,25151445730569651220407800007073544,20528056748832210384516832245718797,2436547711122496689609221283598,231612120100727836406996052833467029574441650626872008883935153799358061649686,309522350085040771729628952,275666523384999464892768035,1911606725720009005243801575216,2535602259293131206179828703059,3451289531850751329238634256969997496062377165237116891160383486599052,2535573237251068093547028455309,257529684737870812538511246,276871759909884336914472850,301050276284162521898819475,421287938664849875623562273089994296919937801536923693776994934676,279811905220486822755186775288039219094,309518216843190438537502617,3451291176552575324951481409091964138599910623902822923247739460296602,2535573237251068093545686474651,3451289536069748348101914716265599022925873364636146430255589914681254,309522350535453511024811943,1257883697239326838475733704624,2535602251470702804853476204465,51426750325299057082981605616343418703499838398998472810668004,380830377106427428381630437,577747682051795690278022206052535870723740397352624127]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 198068798048807730363682622208148916187138114275846102214143030994833304598652669745521088216137596430142656692700960226817601694708025685175993550757613635853778937596362954929994536086279511385020263086493705708052641225666162723232837659084728603753096200695729798862879602843725049363737175032294498872235619586992905675372594257592777148238156322561944942825312931844793346883568655314670212521131530107423071764497678095911856691096440229958785041486616766456454510997972521005245562465208696588687384882224674346674902321065374422470015016932569700238172775297838619678809368590787002634364507323608310015500044732952253425549134202920598460853819576297616078838198428179004538274878124128353802737096720115571774542774956732057848982117920894566046061301710645662885098191944717021523706897949622073934610400834588231214995096146770874114892147829296570586564711443029413419064610794970608819506268084275025002366874897788885848981589450716032613209579832683767490600141582396896902815103565247169715954132202541750807549370794427536350973380289465638087157736349741597088247168130025293922189013704073520959872947590922202169434907092458652006706437476273014700937132246385872908330819425434986349206258738425632085072843785174414515828519340965874607070552479472041486248757418199848027695423526496227125425387150105214283957145712055918358544763556554977643432161258590934028635784436469149342357091688378535414822266630087476480575747903212895812095170090730831890007543470575720055226172746268736655757940894529200580465466968241300156798656755361451662604068775376892894674273640057433501906754237161508959689518041187411626639735085856650667755367628514119828427622722894567285057445872505466154562304485571650446615101860657413451898699609762002006514039136352283450141210792609779368846949548851474203322390132756649970050093040428169906430870911308086096778128422253958689385079879989473719604877939761818017604349601561008576564926672415384771674727358585433916693484407191598836131835655806703669467645325668355419800468300106817776817516209403615500444908427190145469569627235299727716895060449466429922265955859192304628899944825885479642601293768407888724384571949329287710539351063684455977044392371641261065869947631347256126919074419907909995632737381821000590673179895758663179649944553297586321234416551505660504522089790008611002210679012259976562757922644360646765810022697896705233624810694011098150134165095890991393628463713169961544086538359189719948319975912598465330066402663812040144094460607280749017806047706581798953520368211147592868562619044335264351594649395038185576346275361385672298750610794098000885969302203165173979389220202068188172772283224312808907216888704861396543767226201133237377332543890189666529183748987576643604098250294038276733742672952900187716058334575792081758350329596171273045479603360674160709961612374989479163748170055695403299227630879604349490591346439429278881285036439391276267243550842644418929243445199091140375526425007322318676028756833509207013279470158353443173762239272558380788954049068046709624631475943187551050590710561724537885498764484287096480252243783594466991415388313840014011923279997097502653739602249660363705065)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [615297653276973453119082750356626352840739,3723878398533368230394339827755,309522350535468914121023533,20040902579736923990031048924274737,309522350535444721643167794,2535534551182082512453204746317,2535602259293131190792571592789,309522350283243142510420054,19473421015406978902928027141546111,2535592584786602453677386997915,22067737067318341706502417332707491,231611346889444258490237217979851769108517896816382420938291372234229509169481,28272909933260364311193727398453754688200879920850431332518650490771120460,766318296273038641854440794129207427487286695278518636,10304424791459979365719029563466093,128620351630577073501233893024781413473186944295280,24015492190628864643013307981308274,421299992244991203694449627257651100752711081835757186419805561204,28272909933262775502978649828706273252035517435257180805800382027220820342,231611678348552993628905257711455684634346321110376494951798486917752959181176,28272909931617270945585606231106954995784107696173759600752867934997487993,3050406366572054293003138376059,1897312203586702273992843517812016313495165377058786899655993514657811794824929661,31073909396492041102154636983476606,28558900518836120726630940724339072,28272963854800007129224204812920859186753472876264938808366413420841312642,461828554846766162560098692,3367314186239072009213235208581,10080231914506958635764007039334807935257092519590502876424249474665615193975457587526949789409674,304683104094883408097714571,2693850619857224027070871642509,224886916450593578097123727,3070244840157428127488770417040,30586745259800272859973932164882834,3050406367162404153156858847635,301050571432061099081245076,301049538324314381729178005,150911195712077411736101199409029403944590692524439,85080409377227021309897257387905950109,29856974723800339592247008747102623,3050406367162458202950262366625,29856974723799454220641849069543843,85080409446566170472139975737039692197,3723878398533872686337485447591,231612120087262678239455457375443111999388096076382536380279347132358200304040,1897312203586702273992843517812016313495274246146281997915956845981863158869008809,1897358344798378649723113510220658813899470939958966584970639654792315532676604332,3109815400085126236027799642542,10304424822893084197823454422933938,3050387024349236269293706846644,285341177433676756256203191,2773169452988929417928004313531,231611678213728574711489168518035267354071594310501336765838210505072446448061,29856974723799454220597860818657727,3525789855851890215112350802370,34683914569881133916611,1812555803146926324958976582084,468279051928487418082532183566573312811463,3783299521305122741461758976457,28272963879483378958064424940383173352671613761008490041373884963475071436,3119711666549271614484414112205,3050356800613450073412544405966,19148912316906225125729595191337425,504140809734245323371356629,1259015559841348441629013311909605831710155599722624674191214053046375192707332539181980393955,34481265074602114824033945548792304,24988928990018150608837075683680756,84491103979276914145893392803131318053844322554766385807167508681238218724333211273100711572296376824,1419737544739772820368623050153504665748376406147761352409166192577845830133353128310845656161587243344734209342801337437324509913599]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 61756866157329783223381076578317591241965648793194768715798290187037035865984165084709660026254026077352985181746398531358215910303540250678632537317274054989084391737024843729106570961130520800161930153089602134304310144357855486298739439640824278198868584129202482958785109032937104549132323160367186707532060287283717520416753901767942021774532344815760876058983475596360965112654419848493872825272204080779296116448839599010149429416564522182600277110348958074045660207489510835491420866759394117932446988353813638093163188932899592479568398852654945028037233564922096259582318193124887437462476689891978385135325676919384374106884893003409329618040024025945926999955232431992054387739134900021901843827610202207097163169635755334058729719505832568426058497222639826245480006481040213126526184934870000834923253469324184210040741067869633763889474515321738511959925058957258655455107105441071316102377583456671670025183191559171005495158459459725334614432178113147145070656178339337205440572666525100146417097662471597867606164944948960268613022450086108241569682553444211637432881156823224655619150504151236305256933146970158846368255338087626694098813995769180049920385450924351691958976944774852693367532166237267815209216226351349944619203093613292337924917454612623754410428417699664879236019461424844162740483629418247202190283907119673981751773212146194627323336895891503602740768378487808512475784015914334822792796463454276378396730677302002943651652993673707682217125517346187888847591836275832556689250172099857169251439251518803879978046622377517680944306621202179691436455415366731320605606572061300678019342983288227182853704291519307666468954212477887291603085988613717383308556616327030156794392039838657869426168731584579379661755117071490365005838752375653043057158520407285355580683350257194784374196720522310510300154841807197105944673913053504236498509435392286103558679479167311936635393384548389195101816294757335515024911856008172775444626841519547712749605510349077240201627537722915416809235524208566154376843581736704450239668669467076447223672610489498484456454587199670909051913379603423056918450717764865905438697914497301926145473396519819318599924857453383328257955877531217777394838399634473617581034013002606390752950847424604062197042436799777079960952801919964032152175362980097220577390014405581307509470506294189522765598532776327919255866105170723820221096833523439268610140318576712347443334277466128926912123378489487004356919336118906457476938743225743165266025215425182872092603226731156883105958355374038665033658025310155380466589516550931165925042638134598133187241056568151665123111965663095936406370294788250706400641550689069296717041383167366100479086058995647817305153035699789293093326264768494100891525185900453157620692647374347735591053527780658290826922351808291277423221294359045657070213410586347639868832072543816977228374163788868660600479483780176989967784014799001416658425175832836472131171028249189065824204607749306132076671222292717217273037534259900123308834072115532031900016550213361601117)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1043058414682442261412876063622170053411900927084893142175134018669310410916352710928807174690,10304583293725074879822016734470691,76562320330114378163553337949075547210507183427619417732025357851580222112944155528473352158933819945,295010370147117773816504875,25070177490018751505058565048181292,4209143639198070324807473799725,35445518505214826040650586441119152659823193793089,11285462132876777697620708247012825452969534029,10385851610444499426982449850393166,231612119925502998236428959099237719028835486374786500791924706884457570673232,1897329392027115110745040932887228857947294330643916055985407159592801169718780499,28272963877839682402262304427153297064324701187135777782692613443759809108,28272963854800006638810665228185483920920197182072427885421578670004150871,4326807392415580442644604932015916781889430104,3723878398533530359980925166169,102809329007136182724662016872282320405985424078353884397786820215914038583951154167643226850039079520,23204007592449162097017086804533857,2080014525801965701904715870424972638724708,84415795379334563373445353857765778021,3525783811222792113366019252838,28883349732136901950712539292803687,1393964742372168098763281358894926180655720,22555000228333510446151441266057833,1257893375287558382342231794283,84415795567535306647334745246839349870,696978715322243524299593896481138640724591,2535573237251032053748987634308,696978715322154330954464206320450073666181,231612119925502999040094140657963690573686400964843041628529402383493489402563,69998465294979620909009147602475557499293803568449327034143084357884151097475974977054738675348480814,233349692191672781339009865,8544983083796968826015952798559642628939529685569380828455345489026748189975243419267446990611353,3783299521305104727055732286411,1897366487754936764655166624149625001284688230007536622724553364101205645717316590,2436499347153718307328715695087,463037331867347931431347184,1897366486429734041522142140544574941374468751976680624627413118946545622030656504,1257864358263297914518566249465,1897366487754936764655166624149625001284688230007536622724554545719647078169093114,297423793991242610278900731,49820572470666622617334605580120116350084443909779292936905727]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 20786717375681537936180676266940735430468638137628816119516795435446360999268747758508682884198203489803400510506757985432822429508559153498712336362961808896352349389973481978492692490171874146023129907158924305267123648038454935336696369316500278108914865926191533582657610380406175817682352252069857827457558324551915661753049314437614609006607323902019770035169172641313868246385941464696230949030413307662356467597714349301271627356779217070949661177478412228528056657909056286608335477481827424087050457046638054776084059157993273700255839010742507355390076913663498281758071238243270119141750266834510503558689149495034234066390057157743461266241229793885716248976909198410050551588540177864238295670468979792123632603838950797646789985823848398669671716952950208776091724867842047584500405770430903654058465576734859229663248529943674156169577611064873686238984718490013793798668492579260079846637486771879251713090226145467817903614104434098405357061302653837118081903090947824671328661698456683237518584232583911074534422452378419327629756103065634575372051771802964186016635901435109759846806523857878476687291224512739329162491968041500078730669236979270604861131489041443915062939862786908004563688824731538244812651235032446990010493807566295841195463075319872147827252234294513973655017074711492541599655855689252177464801180719326203014772723886527699555774696033021460829074182507752664575363848145982101064755161156405239949235006291006478483368208325227660836141526643785909505186841052529184718975826274427487567403979847849881081245293059253387680040485019731059554108326726165728682612264209553695181711526424856617913598734251732092035300184320338074644501014897292472240000512057320981488696997097296204866648706552970946364406350682321064776547689383427429430392510607061520710364729620443678801652281756652153404412307350586793204945020853211850334781526010646086267026327276399962785589141225217078131880984108543628574792261442080156586119333103406841752736868125333565650814222601232282503356016939507996755405271710053696618502362177759558671395433782031734133060433302495402179303963493664635493084308337151564789221314070824811340988920835559288264788768361499758908754819493175861339878470291971946129720763360860363183763154834310955306134992897819192992348600480833769599945138856531929580127979011370694801394832466887534708820899661045272667477598665396570355847295113763512839755078155498522049495108064258183938765453796541197371624845902879818092479837008750979006081987288138216465402361834785770664806231843347046128181214465869024450307388494366672209524898955310681019759167390562034174128012545612746503812215054918020232911289902065702436916414241437482648853417038110137251656759749123377404779700532524059541867667922414599399780594175215998481123125730744063102431479938052422045738124757177123548046756546253573171996361093523944695696421478167392922580239317776075908)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1911606725719918937649300939825,128624633983424574551147841604515216811064440693816,28272963877840887973534563543641939778397801965587386827536722478731535610,2535573237251032053753551037694,1897366488086166666122394675785029006535934768604108297292685001785171949650879836,22717170368644487329777069427565943,28272963877840083450140535425121726326077512174131934096954446291932194258,28272963877840083450140535425121726326077512174131934096810205759530771962,1350389320569647882280987266374097862960639]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1645056250009192032945249858723596716424860043726565329516509957412878800794203415758322542189234785313416389094202806500450333035097645284818105918373245408867625651898348291932104315640780664192383440615632094985821754668250620932579960944033498735463220176220296638069039280596627009169498829321746634509603110934681107363324187672763211951296725639652211541130400297444308375928555179702510902869979879201927807761336604114401595714281643148285106137937870284092265195747399470311937917028162285060042024831913942354739731835794508526089031739558869153265189876368326653024104492705503828479184157784050362050285309400352454414694702230155537666347517567892253226149726428939848709869265672979921679470637257920739786585673561623756144225701752469840911841624338632635509096504004698804765051275310908594302690344985383517966769859784438011450673378171594778392349492785058922506547137607285416755282397257725241917732400905463862105597380066096268835297203838871910373358724828470923977783549597714074301330402316925487323465037763375810493956747931718480111144798418162395562094714020748671937708331699566901374483753875687963070804633643571812674229441508700856987562615167586292103393698383852488766466291563555311468916186659559052026899281142956675449327554899852108156178751737271520095183089175397204724304098084397573732251234965735983539217241640643729019356215285400177415468883632792247178879489928635029498439810448242975086009631998842163760783142679669444168586161554891990124827824649282985199144115130098524635845394201854865502065299470688658830992080667652773071267709985230852040129453506828225545066049841920242272911914134683196795411254724702178344289816210210871373464890197914838587667487718662127022258909289001294405007801639955309032914259853843310634432770970781221247808139569363173757125895160537871654027887064932628851445134764544725263558092854904600340298375208910238162160266929649315087240498145086674178272630011348126696302908492309612258096904354392152123730550975290192274473634226981421564124186117296977965487985203304785053228598413601749481704509208005532027582249319087568775539593065791904580069016224443582952986212187360956930107248359571450389530666611036804860103009369791716271935509547479744386728007323327882881440589917813181899069695801207978010562957107900456077658157949862443294719769225283966202651231379547453742132116590885522162968920541746115529645914255446071502269451393945121282115917794937983599953161163461040959770641442262441681940885745465172059540534412914342380781576197111625295136032102038009357423808267680610190333970385755866552229103347022605059782714030678845651264249114186081062573987310899632664323167457183778216650850545526467299319910874916045448183072939539100100847447122504872094254973881100)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [231612119898528242028385084965239258413918488725231143396756887125951702279727,84415146411566400552751388912343623221,3451286241846561457743349861507426966287902679909443472063425441343146,696982703330798934589404045295049543493291,421299991877159347350784244690736702945899017620105699596499330808,2436495720228649482054496200441,3783433712218764044851245459196,421299991877285061702587165616119135546365745240105659621350221567,1897312203586702273992843517812016313495252494662117668460798389469009334082086656,5298050808033765569527692026839761038851229527069896317754431408056065,5500250408037395367987694639992408268903508188827393910491706429449986,5338490728034491529219692549470290484861685322292150475605084767954691,5298050808033765569527692026839761038851229605658339616883429352580868,5513730381370970687885028147535918084240326682450220897603260290049797,5351970701368066849117026057013800300198503815914977462716638628554502,1715311618540273324953145146113306740726532771718598343262916637108901591457864908744081745672,1897312203586702273992843517812016313495274275392056639706373048383667884580284169,45168479284190991875154150584614240946096756776866399811950873430995445514,21371255126686606482388073818576519989379970503856903700005995403976226547773328271115,1897312203586702273992843517812016313495274283368398269156783163023701471744173836,1385311790374086578977656944590987277695346643419317305353820766456068619096826833915701503757,1897312203586702273992843517812016313495252493997909378219013105639655758079600398,11882470945724744775583721116631755807531029414220817934962581254664540233039015721180410549511951,2773165830933891100104580146960,295009779797226828402894610,29856974723800339718409384119150356,766340221518616228578735667886191775487609270161909530,1897312203586702273992843517812016313495301497982059371740125612192933322162382620,56375556011562765330212,28272963858093627812427681602679214040418559503095845778445499810712561446,3723877189607782855722345998119,231612120100675179256776447740744272457302710650563491643729142040218330474289,3451289534463080023058116837162713316979239425569848443770609452623672,28272963858085391347692540169981133794458233368195319615144825556917200859,30993740473301988494159119545903068,1897366486871459241614939807940027730465905498748030656113210192861117382080243705,8544979000274963720512251512560590474809751382508633326577848980381150929282853870890175593097215]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1118691203051094975652387954680349918339020039712713691881721692459695001160585423311866434263671396664347440231070557794361142239027261097252940524466470264617668864053847755439220524031523462562709405895664169989356312310193232013607232855932350631682442263498906108753428849156243882340771822338766355809166148850134448677579553731046608685234374083665901878213420074505825667890876674803078564782549581847817779074822295853795236432945099305970515336449720812892538230031173110797131671202903701703487597891494442215711778860706810996739076945646462718118997198934984223494623996855475814132580253320845347434206497558663575642919187086962210999446151222282264525480860388271264434778836816931927666318860468452585946672615911400673972808502242454670038284433831894899855267305303177514984752469961486599386954589985063960483126120520216084404563123233214995421680088602352149234996571923327113786084455400562039260283267168608346331159295568411110930375836120513448618953466961360551292030251127238363517907576623231589681032555754175239711912709177977951700406178945712202720386505452515494905363002671085557564816151524940647051945221941340869240107755622623343876393591023937090678288601964736845252837180949024158944007843997833756057536448440029107617798908858073752989328913611002111350828366920398901272267728330169962365071011355229317729100861161771525492569586283202056082035374477357767388023153094704044873772684945192800367936746140748784294424200261109531934901574036611144825235359729112259547955274611499292264908993459125072911892429204248879888089233832470250368209278476370428484055881744762574242645650005219866319651416331473116342702707873097203299626440086909626861031534544287665681804675770503688861117248918330849921812776708230292352131575909971316306137796227182558688627112101153244754668501354353658773317233710253324317098431684903718518359787835874511591387211083312945326293644691078371310864671221811116799347703275000669110006491320316456146231865073940019617485892529649716161911737837941063873584370316875879590573003113633361036174225000245838109663255243524093506938116278424188436412776323578850910637816572042905644022060206372806182805866524891084847392271730353089932998422576587181495024662846202915062158975423988343258266132139612891614826883223464643777560750984701562265639133512516478551599254743859596903696208069599863651868132993059396736368054639427587473131924042642140004517237392072056557746931285464886604873254326955227705718651176353464037728786470668559917222686554072235915834873090231873632883438952064905674219587194866652335545515584640694601976810631766533359980909032350439049666227011507096929837746735619001505961453214738087193173117943147802866210797522466586555905387469267848813674631217771098244764912682315276356924920734404831126065753972191396626496916184996520593332865002392677525955942677573683143367729654333053268159150098496196727279069)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [295006385145924310243321950,183777976978065778931411039,231610021214899020320572431539092621480621458201696148003201893801839963940960,299840317266700586930940002,24015492194255641885658020816922744,51428221664692303143406279868906738182810355953179735207356750,305886717522460378378938703,295012731564508997546551632,15542781571782265028549374097916037640153286864011727992652879841234907339983314626898,217629080518937895750248790,103082735139932515503059661733631113144257717025342989419554939567923712399556268615153023146931726697,5709682301696517112872505862614483629014395243,10385851610443909113157687534594412,3723877189608089100496201886061,10304583293723303614053386203900272,10304662544863821337421197337340273,1897367389730107143769730378766492859348972118217386550409861470502609993671289203,297429254335577019732666743,85080896283817785163665322033730824568,2466273990020326920764349262201,1897312203586702273992843517812016313941327298964105877095405426432701059903465850,664292329748109851069134687919590429305211,411052931922660649335400836,10385792160306032874743317551556998,3367314185206000234111855012231,231612120114225918526872401994850332332029073895870206775669159963193997437323,20771693319791555742423152992594316,28042366043825785514381,513810151120622790387411349,29856974723800339790458168908753303,24832019504028639266425929358611623264475013713035659928991253008717014118219513014680,1385311790374086578977656944590987277695355625443049604024212807271052196969295366791402563995,309522350427382523064330653,309522645611279106643569054,304677791504665360061704607,75109576449606548619117637523169552800,754330691791814218251819495084514460463514874708666787,28558900518838481963915570269694373,1916611200999409928014089363216950677481895,3451251684643919728021677522914412210566657614100375765106643818162600,1897348391485809786904672928681556390195938680539521532679717342997638224796363181,15543129915099485356540167277116569298424958956334707124019368757276564222247844096433,696973397598874853084086703286658026482100,29856974723800044570495393638951349,309521760167576760308509112,275660765694750342608234937,579274657343784501690655370805927760746330578144090486994442529212,615299647443525319996192575471843457673664,696978714916436810610239316012835801704899,2773151323824055724554484132297,127329866736467181753548992250201652777507032008458823780081158058623493673757689496119759,392915059933536515078498768,5351970701368066849117026057013800300198503837678151189170959641881042,167502930630754755721655959489313647061,36601583168238294182362,1897312203807585121976335684790244340515991564242801476886075980759124254173080031,475120244689819433395431904,1604554069186609504696944339425,304675872592813961407408611,270825949643542771864480229,10304662541230549940045854631143911,85080896402679373814301015759250827755,18421450109367996951436727599666511014476196333,70525840039762178917671576989654463522384851479030,2535573237251068093547833960951,15542781571782265028549374097916037640153108392700636337111089010453363282364896324088,296214868171627981108357625,3525793483219698919139366251003,127329805983600137432386106974365806302201486549527112997162247176610536335009710747855356,18661698726688610635425005127281150,1897362867263811512916074306444642913667709176045822669273955485097196288738241023]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3465051603343776070132526253648036214669585262091668965672411854940911186360322548128842117501588398559592381594167283523051147819438414900715850754532685596730581830397048442192616004783385588621277109885161369686785257393256658512286462272787763244046416190112262350055526148287000980525455235530514245126151811145407296230556540898417463663366493126750654402779386904121671675518098044945834154528274749474059333872231348032230600642935572562796777307190071669246156889802461347889116474593773282020226607620920046261435334608453815859168099116719352274627694666154188343370288601715208622909700431126199982421474161114339154570360333500177105024001536140564180262510269491946353556799870365121064424511859700233863264520403885826840133944349489670453414688329435751669284079586634426734505782050362447423382690137797446991790153216481764380533306980898641034383365580566682811250757333612491397357092352646593325626127205749059149048397180578498680865681983484042784878200766251452260135906394395035334135027094246452377253095397619011309580375767106749791621992038810185633806834040834573055956689300876336566291033665253480903359065954239887906544093031453305445817862991454789564158444382613195542840375333265617120696284829889097705787064795385907167468179279389060287112220029088657163475168983546566313167509335686608427533547643060697122448678086901195903371286692569112042858763821372233550870665752139319994468102382118435122719890484707859513312292472874279808898238027348195726936782802179869189678384175215989902448234743314796979816355568640944435386676545074970874172516089714931318341348365305543443441376550804930563850033712921763154803760000592832295482083795468471416002920337325349993816949048639681256483043676724593893000307299772788480060979288452182262913050602236231679998951884702059037616703299126162117523415304577437415260337543728659995044050833486533894975402458692789031219163832160225298684766373461316988254599061854241592404381982652555542613035952040838580666742786090368783587357180984250144608654456712812570505095876264582687040329414626057180146015373114694433812519296118184173749436943433112072030768597175650506693161303805482934388163541299497715277406437784385398027379592681462389131366443063590163310897550137764716740261599501274988063199137806570823361339674368678414550261047898998919745357042820305000886226499074304832759324880719789954478781561092243499699133383462215051214145974255607993589647517975104362785412340319934153286290422351951741573663019770048811482562489288983958933243870211987369436442002231767543291612321394635162682125136457584090504981561336327438431139485517939480896958951464675558768250062202040207970945964509616970415343957199684445489940451973622186580444716147657525638185415045442834470674572367030714338846862101518609917012143482335019200767295585850401404298678352694215740591248492505597906083661395672264401367856126846582881376447065708518702675414407548209599253408378218945575863087500726153573430991997013886726376003172140692788005010216823446944268860551026076667946586783501348473823633)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [75109576449610175839352366977792911951,164838389539902347829720223648913828527,421299187353765319232264004012503259323189899191245930439595961018,36749301304219057400543,36749301304219057400544,421287938664849875623829914705466469711776154012110132217847393007,2307781390870665064049204210531,301050276284162521898298212,30992789678531565876379096182631269,2228535091960331296396007844712,309521760167611957566516073,275662536672268804435389290,275657519067782373536705387,249913362488490010363574226686024395632,257528356446190115055905650,297423793973223808626895731,4288404439019196556581108198263,51428123456270911410382712169468083798388172752197442083924860,127328713032220627045966041328910998226615329519796649074627067213896351115409475400280960,93546855033417257203232485104320643388398434462594,51427804697197680465462187186897883723620426912739677824789379,295009337021345646195944324,233350430385732287898364807,20446778557613037031151645507857290,92082632247767491229040903234570260993557411048333,231610021363186954914495672190203929780556830029333006086949279001133305473934,28272545908154751946197265897274883396825348638847995139781597167224794001,28485105777428551969686,51428221571904487192541915397991195523318979601263889918897048,51428221679658079909674725751312470869825094074456484447431577,51428221643740215670630455633538712420989722583392286271253402,51428221661699147790152590692425591645407408328924385359342491,51427804697197680465462187186897883723620426912739677824789404,309522350517430324744301469,305885979580635435764919198,28485069849815329581983,34831578539479455083424,2535602256193159359715667913633,372356974671531139325012898,272037974534283957713120163,499298908349729660140628900,259946208121448173377924005,309521760167592156693441446,461828407164722774384028583,454574852247034997724982184,309513494891216874286918569,2931588309728621241824291498923,231611125993116308695633620944597568285291683094282029586496380353620770466732,1257864354426267012416873900973,3525799527848742913905338264494,1257893374253856096694876154799,231609579772740520320591158440466563945143308847635457745486175326287120214960,1881891329073755308344841186225,10385792179652536075982462998850482,10304662541229516724192953669790643,10385792185695245847936828789337012,10385792168770284481455795869625269,231605493601892367430767030982912147643452804816746447711913270832252416306102,22798626846204369433636498041351095,71786750255154611560057517348058442680,253908023169185266345754480522927451065,1393962081968589779969775624883709890112442,169105443160899240597858513744017001671795244379616173071653288752445121940904300746320827,2248712171553710565360928662068665895332796,8609111332312869395384153244458934500662684605,12583341691886293396369587613968641741242397097819092476634378822515389420490664206657503434582974,421299990822787448727401807663980454470760241404869889939030846399,3451282951440391968684229707362377770627856387013026801083789672885185,1257893376614931234149139491779,28272694222417619580228060572510144564680103340887763912242171778194910149,9817854989305323991041999526210505,9817855000189346382991518945815499,9817805463234778026106722835803085,231605493601892367430767030982912147643463438640544359938965574062665749539791,64474454399206649762949675171860753361,1897312203586702273992843517812016313852124322155233185596944928753339726269983700,18760793802758283043340046881282416458579236264863977941719960329410680407112819092438,28272909951365736040506467222379898129610825499870373292846500484433751002,309519988901836724865346524,231610684213963412874056864436585450360388538151713936555184299663106836966366,1911606725720008985452592540643,10884026937243897532069148304969246812118625254,231610021363186955316279232097206165641302330493430026790527469457099642022889,2535602256193159370712932133867,1897354724970117652763783361691848785828109634274741889695110224627340968303963117,3451292824668455998956224410499235033666263750027873295810244950010867,37192960029470453771253,29856974740725743986920746115443703,15542781571782265028549374097916037640153286929358571243515402743501417163420915149816,3525783811222792113367361432569,301058835699517911549029370,32174472685761461398523,573442467014506416125940447467669236935019291947013676357902693000622478398507802745329762827415787056127]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9443178694783296461709089445480268322195506385528699800234893315262354250969566678499934252831525122359842550923608186089130267944352936817418765910945530135757517581131833399712756223018069571536434453324309649296269061319134538659877875657628926108135623702476770728645371481900312208031210203318583439621801069708672126001136824590956167449667716488599959481946372378832169172194558576366193891827725121340190889988522449940893789152536954981505457678620256853214101446793927770272090238568974377736971776256996068528601990383969372100867067074346048454849368052835277148212801403871030574803299728830482896462286079366457133912897757776728446918510351031076083716994212665305588870811834355924219946179922763706945749547392835672162651771400205710899617685211113454656915052112254274865910646409880358861152289257558385913077194675568327622066869835681465946498799742862476864020645215835985400554847042663463250246926398482103289371451054439924838057346772275139559761945408204248614238355744284885859011761077150042759489450445707400532390578889738758326250867099105857249869356468285279631585731056903201100049010350020041063320990044167445212275146606696842640565825646915191191674561001115760547922711557346054065990291862152594895235821926425973961196315124156616858686741392956196324198969242855663758632980009497739697158469870331837800557770055919466889863248702208252494481952872212820987481119031068550780102014036206444186707289561440622268712682139494753928821307333680416344494253437057220074308799783213112268247296288058738996879039672833953811968102171068423830955311691057748548251875471742562344315521469676038085566873825202592452301386105267469049949022134463444576763811237055697604431111778828332756322359510217175614589859843071592188839685770141686700998405643494694603559062843317529981808598989129313933112544690847494209112512185048979843954200274846574715324077523946874788553276465279997555455414907749072089694840171231293819710776886443733184157872386968972953451384613436332870992092151044036480443420126659969689442458729275406414298713817442756790447977005317023759476187850239224390617106809016030171614352449448286404435643867501981759168860544046640404943967183447898934360708315751107393694171401253385039871699347832875132828648835810948911943134901336617361396979364442899405679443513136712288592986319162966902895667471886880259595084209367237719532318978687501477569016431391430589701150841545352147793360978966610563149818492344172364045508317784765964999602811301611809442145700339980855442470060580465701668449132858865669247875207559969481959475917520853683575446243568161966113673718487986461577629673741744788189808303927374980310459850038092170029098565799000068557473070394003715442709987555208016363462947780578409452143104990804011374374530132746717767328402809427777491752758876168967350611857696548360862971581064594370902977026231071966649037005346043553416515333539651887748914488316996969340533779980157718018581183257864391771301659002983851491918892311146336474664758467068334041144219128033992063549515814563826172857083702213239882510687653107796044582835213050806946775350260027086862196042611143520788106711023537388888320833658230090865574378)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [301051014171944261736049666,1897312203586702273992843517812016313495274283368966216249438811462507164388764675,29856974740725743986942751649836036,696982703330828668123036808334367241251846,421287938664849875624142157807346964839527520361245233319099935751,123632321422974694358591178550652742784,309522350535431527503637633,309522350427358332196891796,3109852884902137712962876288233,51428123456270180570344731039991514127594111225705333135420849,421299188236497717278666921565578917996621183320021200911010278844,6277679483068732554074903029368541848689108209405847842237,1897349295007227537950959469340315466918231390170975191954230261027398086298611134,85080409486188720408187519901994626496,22717259503954093552173531802119618,249913362983719222503246424401524436421,164844231250270890557362369942523751886,127329077438297772014430432361548494316774642375971255705475755359721017331810965627252178,3723878398533872721526152506836,303474179122051077823409621,210375524880676382836043222,207957673241447123949759959,1101550599175946048341196533011340173444645951165181400,28272909954654334748082490821276523551587014765932061719622986021878017497,180784176036588914836150370941794528731,22068380863840977474162800867192286,147561995675193791893482961208871529953,577178715886418113692707796806582042570210,3451282953649980819397649044676043114701744520616049421327604309208547,28272909951363325633440078736966585186472313755966589988355826295180799461,276871759909884330202279398,34978125583383227969002,304684285605361614123314670,1990845768713845480738013851119,24340585156928443155325597608619504,2416720116099134423836301503985,2971186666981141018193452117490,231612009551486273810485429274242989509283835291547700580238605642563371052533,299839283870492569139195383,276875449258699078823489016,207957674394377424649629177,10884026937243897532080031589239174628882165244,127330170108019351747526607656093629891232579678020496705271014288794998410356164693765631]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 75463343129442957220649576994671678648749008791222045824061401232916343299834515213397257371735657850232783706589259048784533528679988514683558577183153825246572398597805964293777130496323574519437992655199966666557371817500476374834604791292326215565216776616408636384351744982900965229917545907536577074445954567479928349804842608364991696180570449266370926185729900885577642775911255558210697473780578047534522691036837296776397709456951227741560981630267547124161882157396753399148831458253076161273442923946521932808452295473064634001603133862093146847284227953095503172559802114638801654001538420921733377418422936310421783566059055646780104960875104869189825470830317252274640765643391401150260719359839334727857113723089243186340580396834351482307869742053771813568753194408029507463688448586686437465649736945565721485411077839135264179235924391580176617564456773545201603337042876719265576591408625341982914850109144697422642447588372253494971428852279214439613968854088005939878872008543078156165562620592719256334829826913132512435484600902773479791076837860177241435137819616048118679902621690755958648721282795127205981943653058070463368314687374588805817779205505924907233577178310588871442749415460239080012508958084967330944951723278006298051605857283989993129980587129316186773304376232871358202480752842119598373833654213861136903849399982113876532742227381236304658764188769651162307068204649062762312414440052125314263380405810000761754066254141737150327388587554642123733735028749963188455828154584158833320299444173871463011338950666411904985455912210529648438463258261437720038296376448954642428489285997986043708584728986937675106675997504330461951226334415215673227225493483576100615728830903745471613817045021597387435135145601013864587904969564829514415644711759422061476437411192037321775254527849186415778220122723433703933365284406941893692806420454154682738580038005231849399607445017376757806668468934341298153221134447913094003873785401843547985568498643066049905519065142983005142603831329341926806249373132834521417384200431414081440575495859323655629234775303143513002946722161054657133820008720397536880772184833065908583041269531746858581749466916408425814159660338946354907474393703138109977398539110639117782555787255773034531114915345447677510331810561783629975938079679780219132499307934526908838436633784105916460676365808391412145123278017141868903834605739402642350731769222019664879926740164176954090781648394249503242962187704485312801223325746393287656819875024779847548353028253702618990128895804033074692311281758622810435040934191846756006616791324123633673537726448909604674541397382059353241607188487145242341800219127649141957327330058773835056808039388246577483362604384068380728073921149026458568315164445515030880209601918945698669102163711528099155308404016223843593952415617216735439711865045751325634712758809098563071231256090342307193513321763700032743404992604360900555771154295269094592084372834046455061999471918084144994246381872231922718348867560043832428113)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2456268906358843221425735904785,1633520197175838438906358083278916075564563,259947093583189105867468312,270821817014423907130977820,20122418451814353668154111840005661,70455412472758985807693058785398697504,162184396411408589521477348556355546657,309521760131525973862297123,28272909951363324848787395306025194160382594239138893322406267787911540260,28272950379757562329693849244450054490606873063657941306402914909096422949,299841055262329005497691690,162184964408033362116064822512645713452,210378477620868030871776814,28272909951363927450553992427378522396167222175114839148528936335224778289,127330170115426424636791117575871830516779366596718281476283272309077768241183243606339123,3451291176552575312978859996077207432675324479126735704684856767065653,231610242556069385953703427443097491639891731052491314313393335207757570027073,8544942330641507590179671964970276635496658036406743534579679688542008986733683129958132681190981,24340010752750362258767647353646663,15543233656668264726170790719710916811130204565586156177961586794514363292747748519501,1851340784626054464984206805778353072549457,15416473547005324375427447540624980,1633456394231971438302258719233631272578645,24340010752750362510993420037795415,301050276302181319259106906,28272909938199691007559985716336236427753194297311224307847554654683442785,1911609144309572045044108013154,165507384894864844945265952432606916197,183777976041308259002789478,224882635868984435608432231,2535592580064181918811824893544,275657520292891219922824809,13381427233368117654509889593864273485479292523,28272909933262775502906812273261924178341458201156495466386447798346100332,299841054757925847232196207,28272640267967685189876644979650576297755175083470960898808093329283001969,85080896363065285325252525538802052723,4991226415822092082319632871114500662940359631268610555971530931821708495304363673184454987634416626560085624,2080014525801965721247528984259043729518201,1257883703437594990024479649405,14185331968826975958165853893595804181086996652632653487307728503952916214808371983013735924182655,304682365432403356508794496,28272154980699751883638555780327287040751660773223900354142994540482014849,28272909933260364311187740356862537044966578687878591421428002983179628200,696982703330749425451641064552421783809711,221259253295808386007871184,2535534550296548722723575606993,5665004582732921550186603573237286253338603312,3783299521305122776650426036018,5442013464301227563433993512403014267075604283,5709682303027043301730011855023843929941487422,696982702600533162112558927979952511004480,421299188506216932471063360636648238193692941476156058677759881037,309522350157131355680288590,231612119938982973177064922898830773222978719865164200715736799691822999711567,23041778061239888141703923252997969,1012799968594158397987610903369378389995354,696982703006230871793214283726070234623836,304685908125993217668984670,90621710614964576672546598886873520591163142483820,20771713137706170122253567269842799,127330109584903711919374694127409688354139165797676596469838138857293303961177891328143280,538820583309612547004583259573112522141830186875662257,1897361963742879049137721047462138380413419822311385465539121992141393965783887807,21156343295826908770425506127342355862210053372006416408517494133868722791133219130523628767251779728275477015976157167661005,95279745166659141717159233852022915121746095511509995708360782698374928547132902544515234503143117713043517621627293740128651003731618050022,127328348774392640789694159441412225117949369957717188875025997696297441113154488657424383]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4347289524142074061963469389583100474516639413223812100899514568404874431771031725153543380092624027787370134830297696022611749571789332283323606264320759424746163118062251265079552438536068680240676756957622603841541995954945758990966147090050170856901507577488511640043323551420960394549227285348856081574586717638740761702885268878261375793305354581166073912221953041508412644689199875265854808117120307060785005936055989389709565515203950484425830445346517011791302948130102281229534468876838401840540725991099015787383294411502737934804269620568307562435317873748962935924562515951604448714308074823206832025686508623594431911388786067327882700375492004536527689946262988995725905399342763287388274549644678273483121996558621312638523693302178906904443156067268613154027632148407154987191878309692379792273616447031894771468853239416381388582732858535682432215322394157984710972611471033159168953209027251623223413339253345814729887104593054750146046140041067909517488763454315410395351062073882665995670430647692347545970645705023306683754579185857815453075627533685167166951299064493232925003353364885216298936776192747920386808339787627602372423391677116841246429563895028237826372154398137908032504638141126395420640361280411644127747969839238079503074760042777158547661323962114242546547178298438729756780856881628444746873284373720713603162208496150526093926513518766675599336133639819315841613391430373435213107510007337978771014125412848149850428023939607709491154619971835981706284690777385928323182985631517519432941966437657905821303454706980280922569921149618901022611776044892852956086700032815615407444787214320832476509255744118338863582290586943679401743600321707301357972115581977416147342327995890417033629408019126998466323546499906875738990329654546713597413252496629974405390907277621728689818844876095617705368911351535829642687087044077470059952314041103503925036690003967289086045923854830510772092421772058115340963624443669306333218130863590855667634803949188247653581777690959091350452231405951654857166245175493657090741224025851851465185491195227865716405141535798593148417337081341044310745282430519538455144607353026762480386403310927763385203693812093494060616564271356987649381897033756253750375995075175361406133747076929038540917607242534564960598380820526064612642143048302916344577814698661176997563083029666634899920503992206716353726874975517887411333366321729823351523370581861727841064567713335940573263840341217076438857483312799171452835779379350934505044386112983625779329202089673615903357642262118685160823477948604101970210645447268668498625346073257876481644028845105097071869530564517421670281800246715525406017735633406684878472369216550297274490133987559831246611016637284330201797935277191320384423325282395007998816789209523422276508811470542438903424151166822613509649643588027694999337638849857709882957559643447971628850295769180029814219984213087658571006829601759398210147396015045876979796464670272678485181104818327355499667635082680097758598694631411598773233765786092269192627204089127423721112127770774612159110463964)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1897367389730012783955993567967307080455802862184558804062090339687824849873317947,304671740017731695132586044,28272963787327690997557174870337144415143930820898654804768702808714031218,3451190793542450184106858973078691350198926605385285681725243447488637,84415389364680805607074517873792266449,3451190793542450181108222141153233281341735652395732564367066224144594,37634672962157171814612,15542781571782265028549374097916037643076602409008638232184295283862210063368225763546,162183016791570212783386305151581827292,204721233600967797869737707069376475358,61149518437970387446862592061469241567,19797741476890780271250157168898272,6277679483068732554071579229182588207312175339512519373107,180782877922809766273437100696511197492,3783299521305050712456903373109,2535607093520453959427827052854,4558181610442862904,25475964284228668315058909844975929,24340010715273661994849125444530491,75109576449606548619117630926098936127,28272963866321753029160808357827836057507370908373868963288167824640356673,10421538441719040612388050029858603770456521618486660837703,3723878398533872699523302994248,3486185447329408450459689595209,28272963866312914134298570381068190140026524017413141294892458253354971470,309522350373323932762288468,15543137328507847117202105444557227597040767789366484945356459327454268152090354168149,898017131905344045418068677624732046513154494282477914,231610684200453815034641523644024465349174910414308170217335294305578477597019,249914985616104010056050578976509571421,4732914993659084341961743387427037824045148322909612683619,304676757531987799513674084,1328614575402259205255085142789941920674149,15416473547005324375418650369962342,24339961226686310160317237124542823,24340010744287881575528233358897513,29856974723799011120373950611501418,297423793991242609478185323,3723878398533656513543022621036,3723878398533818643129607958893,379619974628471217819824494,24339961177120203982164851285930351,1350402616338675437877422097699664854397299,19797969280834093634738913020621173,11749085873265612417583471401909812780149915445009626106045144187887927024567760368796145160073593,383168100681519850050100724655469582035296243514388878,3525789855851890149130914541968,29856974723799454148540266781782418,197400175209253154515704488907918061976,299844891680778949317243289,85080896313541645766305691673683800475,23285474029140240721545706242748831,231611346889465654870370086221332172998978620053837260159739218093834163368352,28558900509164714061609924083757474,421287938664849875623562251311921272437501172664432194123750879654,309521759789182032632656295,2139393737577238715814478754216,28272249348741413289159524925885748929845675379375166919873468303175233965,279289906697023172663292335,10480729453401647534011988121957987232322930990679637602100938818792645716107386434604017387712947,4103816290599479792122311665905450514641465785,309521760167556972321354173,37783417923224175555007,259947536305046874896708050,421299188138418002663250034633304137835934300613601516988000023019,1257893368645937763517066949100,3451289532052403237454439027410693127458968965872702493901677977842159,2535573237251032055954453541361,28272963858091819222475206807633231381365593752883593157632585049071071730,696978715322273208254870365990496103870965,309522350283232149005578742,2786652444434463912254317504439941476808065578437621962049068562520791117403697660,279290349400862145136538110,309522350265217748884664831]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1779752949332548665890012566434440837998088179354059758997437118000720567486317486344131063939582126782439279456104421722029624477303467773785762043884033845417326934820389937738332897175773236860308620675683221391541324047489253592603670270753258372116578175852434775631703936895564617203133864998388418940834089213429789393032717262024728674746243095584626187242416138865161542984247629081403042101737339523084557653488258011121762249520751884333670970865330750072302648014738466585186099042766093182304293126201249032518873503907039799881288513819018706393095678179708752277761615047919662180920514244977999112678487411137256630991804303232988439923383576184453372674354264510732432377862314849499174959870473393171426209694992155590472467121069726820948705525311625094787168845546562725855125502911624257164160816683261661605827866994966307172053696422986624775358629982563457087656292994522343814830078516927804265669464445329727418356084895762392418257700035582702926734898077128197589643429691426288671119816083388597547833673423966924292600095011982770589298650063061072460247301342175837663133389382847307293908297064792426447052286589570494243821646627295996028152401741941159789184539425995417327211077661569945024622670215881739856031564967020081485743599228313151904235734134150881659659497797020859930685731654964417363981083726247003083748710549098208943447700866388099919138636723015090893718926987115324822952107085061232941803250791350134156158680760656629370415961040559244517233287039901063246690454377236546462377306238742613026152801587250591036272339791866232534070992633970335269321834662976737714279829774024807770020908421787304509777815654026115341691789209680384250552628086960672600106062873552619176202585434933111875977902909526333364168740829897506117634806830371900518356696909077582991133923830256221704870409169464623695058426499010250488563460118862870486110764429491905859131826367203407264738413149971861436416133589049986959682270010980659616025350955776407840535730055183312532905100745247396551948049868636984535068161832723702870588974801631513427792572443324213840598002356928878569530060165758821016847001406086683846211389418163375236023109795224141377289661556674034953349487775546607264805309615690758501843699366595840579052202759869427764553627124804176085070104759943741519642742565600527300038942473369986887883613269767153729529452014379593194272902714827846664136827856492316349631456520394858320824536817508989662207955085617051288356496217946324168985353420124874048396458207950307238782333136681479043390586593090094138606526851769839665358939874117220719876291586817129510219594731416524323891523894827774591508175094236286310135651605345521593587036781915872632246397352439624337798642106717642479545108320616316655326901609180225009675570659806108227783480863173863830809695239734428196573954488331546931541399787326094145571104518348618911022150468025997703081408202107709686983306463885667577090261447152060401555628760442102681413193664574191460274214214293949817273291672050873101478230)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [276872497725597485986132559,51427534977982488069023115453207077631125939024631914487001817,27585225986601521151314490605482714,1355848463355920025909220346250006740284126,3451282942802045495150706988479367088576517337500474778215803117286113,51426750325299057083025164418739133263347692344086793657693065,295012731564574960190141324,3723869934872201469844639757197,51426750325299057082976161098716359809045760457740397428257788,2535592580064181927607917917181,1897354724970117664283319648266792281231177502560563816066561929822758097868731390,270824768637659073488499711]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 12485007051998889593111895703903107760669122080851952685587887092004817658878707656927192940120104374781677756915681568107874236854492538276042409000469203232053225687358674260674592127723593038564042453910557535334709125851929636826376122628970782388039884926751845859623808012905176699053859254554767528314579798540308748001578023618353383292538842690536009670978752532273837862151714742543406422956559927821288773035058814070686560202411844335497019541139200992504899959748449350395879100726992229542868386467391774005449474744887005748417368882159392322021911716319516034393401161744591854668639376728452446846381482015215425733958696490461375526861734124415606889004224494703248846105549689317237422856850283765434494939076494106193057015512790682361248790310871344263284597534540975096714297653797846886303499358521574133291117881517152785778539222237300500278871365857746398885428787365107035667739321027619573153189703400535661190094861788130149740318303942962887099147502221207792327156010132342706392810594680525540179585501884967041766775565125190854671632846359872206757063389779194152488471816942274965029216606864111170514492511623681874191449847662110697887771167478987438378020043233724289785215242681925371521937643655962331425315752978078452692721983690321633678156855312367248220322605721321969304250547309357003866912172173047022824539673621841960002876003121633461172251154894441259079643962303791641506851447128758154786977589518936279638638461702839797171338160766539743394786062437517445127030248377880972693829841554024699776716551532226578233272951425373852803138734158558900087051460551038101534895276429411265694939889660836055481246440251941444592564650612930610504465501571989051684749674018307798977103719621041380116519959431252710397481020567081889168642062445971962176843177284392656119342159759625149838945603480245372252716617190334689373218422520330559499739872067851345514689944509729361311520601000717690677352751706379835955613512719030357255687680924618594333857227961050858785388887107799139413969186864459831351380429411529027089461867728579471145242636582381784070238083669225939669846317860919916616996331224225274247038773452605613812262902083209332072876593515302445994904763394739330574597202732214725074089553491730278910125988611293068227629567052688090202557653966723469832152585962922168213553744695840165955501995790327681179659154546469191649056635031756144262391745693042248417954659252995825843191745915706958077840671857767034738558141761956922366933932802456983975967227582319256944459978893427644236833452663367813893410552970290196076513977211384587462953384723686435740192539937314144859924566745173668056865376351760762963508335488622150534082893818861780687474394825147603621030973385938715302626827194103369233733056903410173655871629362931225059975236655632644815839781889947348641593692588062171465476)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6277679483068732554074238415340903770518118187146824037402,379621450331966111025312798,34156647478486546852604745595630623,3451190793542450181108222007348749460869335122538011868831403654165543,421299992195918419850889127221296380684670157532981503325094458530,28272963787327690997554180618277756232366678019893919113247353566741312698,1257893376615039338133457253564,10421547426300356104113739687011112893806384953331968783549,17243261658828939994909829842082067681906096438495104888631828096387287772932671583430,2693854246192123169167184016586,51428221643740215670630455633132945351613626089414819624957137,3109858921119466405711731143993,3109858920971676286937010713917,6277679483068732554071579229182588207312175310925217051972,32026394321216353252816,766318296273038641854440794129207427487286695278392812,309522350535433719815779821,421299991705615629572075076588219051273087711102070423937474278898,51428221664692303143406279868500971113434259459202268561061363,1916640452210460521723889052336133914801658,51426750325299057082981605616343418703499839353845159918745084,29938678784529571120187553946252799]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2623914909032370081542176446497848735664544729155733418992431776356651690796165497013875937666819877051278999887808164909801975565585797299414814958074196495159323771058486235778330900425066171871513694477603383447681323953051671166508840206785552736308601698210668931376273137815672096654173421323830919336029610070410776541866178566802751805904603415885105671447455421888891007942782307638207432323380115767742752845485071687924452284346696859017657983050404000951261415921512627564859355696600617264099370161577781767476776490195639951284078195914510766178506301316302754756503467079532237998787109422685454866019285354739998602468600476014402910106867750573739881482893931045500545832467592193638821099793364155880689333447107512050694152189862010327502420660808774576842123695453013471692437356734551307755290562096551475335450564894542370937474555068519762642440770829191383180174334944732500713849137134016708976868128365525504740763722712373267244605616272879775195727373232516282512114031948410170545346773789770852733446837266045082860396382176915618126247523595653430404240089223190951804172247343239375537062412779009938185732865781705057893828146336433455998426418106190700079037097081250706254027683725368940900058198873155233291561880041646422507228431687249082975907940238163032166947944445557618654734935405243039184062706325203799032243599457878996188411382461817823872100069860882277648035321725315545056556235774601271043446833768707923675591453550906622095438038269503414170072648901712801360455823462186038004319631828843779232962661454703630784913468538296114145531088769866237788161920996100822378379601425423058921174376819465011668682307782125410264766117201411405976013214074206652295932380282250171941752872621208077550093126898197634347253597252816356492603520775777789466853276036904039853738391926779055038558513978563824937766912337012304727845879225728937187025255252096733389764781687615403986100405311971910662596539048675547901072289080889047884569349156684686711339953218457974172932367466305208382992578595754929601450345734913909997119453126725426816257305592902416061632818064379886565800339036705454079048887295040140592727149208378386410061910849993137308651497668114716605990318048746290135367727968596515106032012507154841947665375043149252206622672817852981123394154204143876376186368048891701449693141721441985834043321668103254527983036104329460722076501948564547569974070591333507310721115209647568963206106559374111900248539953036458222168080498552418268656012153053334042774518883067603269009109820729148986196087393295042855013891380148020033760848415675799684314462816005720350812591450389861955950527159802192947033879046953408372749649916287391474215398003014822961357317703719229410666196480115923454876924417469630801577036392519435612919613118384520816977978145615245016836260281062721387049763608676616688525545894769734266474994464749379985970875236)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [80808818246,372367009952535209028400712,51428123456270180570344731039991484381973876687628385693644471,290177175950145438522717964,421287938664849875624142125138245654819030010505142003086696298253,30107896884559181428494,290168320431994189867562767,275659882268902548737275664,34535655960183509006097,421296776946698930746850701958400975827116001840602720557176108818,421287938664849875624142125138246222954279879980423844191171163923,51426750325299057083003383687826537032155553267783380746811156,51426750325299057083003388341098186879059845724921750912677653,51428221571904487192541915397585428453942883107286423272601366,51428221679658079909674725750906703800448997580479017801135895,51428221661699147790152590692019824576031311834946918713046808,421287938664849875989606737448442436991897315646440340186318419738,646734717777559273623985843120088017437894229378649452850882688798,673062790694698570298465350041005625517618003228786730664460433183,231605493601892367430767030982912147687026894794339988476189566498210415818529,33647816052534278272803,421299791304199830601928548824599776381195092790364981652536342309,35422018535405177452327,160191284663678515975019053803954943784,421299990822787448727401807660656410638431258927215166343781201705,51426750325299057127637545845383843254623766232531923672938282,3451289524820274779975241073039197546410586182882820236090621452793643,231605493601892367430767030982912147643466094500278564198725200925520405083948,3031252380862871004202383954908645418026735072392048331175690064540651137477981997,51427633057697103485910056368942796283035118691067505499092782,653316736006844097792605719850317419457825175497821190084345607983,127329077438297772014430432361548494316774642375971253046776285707903331242739753032791856,19797741476888418943878138688878386,1355848463355920025909220346241205811984180,766318296273038641854440794129207427487370261384050551,36602159508052907964281,28272653780852114296947162895564766106584876538591014757987514656809203578,2466273990020272877568820819835,3109777922941762106782305302396,170156843342766330045494298533587236736,295009336624980509334484868,3451282953047280865330492591062074095976789601541076992608884159854469,28272154980699751883638553586781268022883720616424539441059794840205801350,231605493601892367430767030982912147643466098070299570718696595748246520772487,671417286137377364256310380858448275012635276366101102058040899464,645089213220238067581830873937530666932911502515963824244463155081,666480772465413746129845473310776223497687068769200362467995072394,671417286137377364256310380858448275012635276956468978806877501323,651671231449522891750450750667760068952842446568866020446694193036,646734717777559273623985843120088017437894238971965280856648365965,28272154980699751883638553586781268022884045174597114828197205309697177486,28272154980699751883638553586781268022884045174559638127789151805281580943,28272154980699751883638553586781268022884045293456290202652882345470637968,1450496941616790133738247206620087378849002614040627189326486969563540090473401976809060448145,28272154980699751883638553586781268022882422403530398188789777690601338770,28272154980699751883638553586781268022884044867550508385014843632714692499,231605493601892367430767030982912147687026894226798984885600519538830626928533,211377918255731105181066004836496773080334017465005121936019189712265391553557824747255703,74375069377155483995670570002712319239085311163494148194365664296656383323129853458222211424309524377,28272154980699751883638553586781268022884045293464753273866158884703352730,156175039014244787901818575292199659829183384637231193673934530902782909449090908603692956,249913362270612562563849539568848877469,3990493394676959539486341795135661778841469891122901606732530092783521,2495977296375096620244014643106,24015492190628864552934718363154339,309522350283243140362942372,696982702843813119293798148591810379397029,85080896363045947382709650666074060712,3109777922941762106782305400745,231612120100742652376352652891950452700273967938857143544494986845866924357546,162184314865784846490311425783475124144,3733773453414660228882807437248,309522350157142350796568513,2535607095586705468466754140103,2535573237251032053754893416393,231612120033342785708476053405282914982724891254764282488143555643107898734542,421294367005526153192318526205831502866425899270431521491532036080,1897366481680698938588887545468364818802052287429227272457804153683543154720946170,278652987367612723889977625160635827971590797731707143918038830824465191843837,30506011848043778122089609773234175]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 6214332966131763143159166376917155335247532008527736743926863897652772017616578705520254034388717763477074399478502325495797476124367012234003864180580284041345878177654201640622768038766985277988624288555185085409229158198115816067181881936513580448517678828476282122780858427307487994557564582129860415494216174738055574362751985210319576855280555627927063344304265131266546342825289874816972004096157647307944541121870048873715794791406132607903776242593041873242015113918306793324216032913032443495428948178010490246402025052499957777208799108023804033915224655608135348722940498493835958124064779788471381183323654728857196370723668833263845470051419091793753186183402488965371974199583684003171699517029682272889059087349064599906990337562856823668529051568575331682285725211179360780857082225453252876841140617887776075868154034721845701455560989855660945993673316424257544650505182857875136722709053901360310532976962581480663454562897915079410550627677876026214869092871570455853043108889210771709487033807498306044634750942467159732800391704030573327818560726244778977454771111240572298328144042153352586909429678937731937020106818056738361973042418679464751916082604985772301436534531575994913255474111647968648552439852971585136704604846787812105471860881385954791455296563830991649390474357861554162508997548188675504863908169245172417747152721362429607878722610157635718095995759442023305588366272000995275747787447438897356385449022844206683105434702881482178081128075263786283596513592764131585479469500576431963738917694884683871568336089089118647616205616233712058983055792382825940967599460694046258231220478717275062587949776454530004356921345181571528640946276011755092202740078990191525306877819104955378632326364429907509847944601546452932010413778361699420956362885672027230178074406909772554925640705597332180062701535170143550460218557854566642996438477978912076418071551524639077002374059485728299159024412858617451220943948682745892107077079521350218562014435451313311189212505502978820017649468612856539937926448049939670348692483175570031194620385739601020324089850268461932379283514614100570927202335412786652053238446275649557695080191953657965697277026696793501982790586202331880697961597181066631674903798177728408872281071355723558172737339700515820415524510233846316814449777630558217324038179858224491484374315399588722733188959889442761713662960256395653937789045956191414500144525454067011521182502305745687426817880065510860369125438725504152000538077981637465564707420830529594533348622703166707578599273353785388451130895170592698410023505348280518413557446300773172214634951292805198650335101653585748524897095216812310517452000278292492835774632249948917558121402407155975770645140318975660598275511211724932790559313547877841239027406993121578701460801436828043339456447891680420159034771070456731073934210800327666017706676778164846515202679840452570335332016210658308647422102596020240750197144519805074875646263298272161528955651199038527493308875625841649012768123355176091036434375674886983345616765316098849842908068893975105957067590503582650530846685890325705544442834529166879699903945800415686710474098702108597143575464725)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [696962762638974773157689732799422651578608,75109576449606548619027552336482547953,30586943388243852857990029369293042,10304583307029900516083010196453620,309513494891214673652791732,51428221535984795987231657333245406533115659179191319518951861,10304583307029900516083011270195639,85080896402679372780652826090961942978,6277736354847410640153878693554149893834375590327222188541,421294366539632542261482023172766019463903327539370930248514189822,23122818560717520738256014453291519]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 565638775756760161343453774099553975896946886159031788624398047580611897930398442746925603289006670903657524052990994365817236211432476432684307554443152816044602851195392888354127584882324096186857110382473451851820590036504297822226059287492358528125655554579236723623655919749397607867047330310666226801230558605870454917372589105890898047671572498337515616148181757036425693321964139714206305267886175391277506009862531310259376113388523309018257407775187930090078707466671341042577497516687437262684326658721653554065140935518003282727996444388869183564397962184407116885233017181396349907604772027817714411629366241534984147017123449867304479151942142014350540294922430591904585082811170115503667571882347849405138276139518257179507506055355402972126140983576761037528002312473284378212199452025567972950903593827603139980729528801040888463677809482911552223851132725258103711580464174451331624067737811903281936617593658795918536756166026052990236795304982092074146784359661710868725601146388194098282402850071296915812322464578299436785499945158905355667840321838037872922460954040294644462203069809151256545495243902237260373304164015842562724416010832079136087976989699404821842825007148558386066404557063052848339204016541479230389602275837984250067200889435024842743308927688518007450047595682468269553245636579963475240438781202769109679273092554814176533690482148886549422214418277229866371776620415745885839211368361570525954572135560218794654746456771573178471778585748538022492327036712080140234808026542995175400009592610443424584467909474737589281247753782775068152821215949613974238743441291941377692566640375992982035685403902110258270666524285928345563536956182579004483177646559810725922666836794740872470421258887008482048128592630610004643810413296216189729908118051613811026599059111251136264343821534357992963169609397537656776927238619277439820301353216272887283774291501985558621639559802472468877029147022946020417205030032678804226549927843179990448020254039014005140555753170787581423361833751158987046469852296303393594703367793032565331194348911095768295176793160541192976468011425193417605871031187894422671070080254442982190739506501317158142364400121053406925098536590388557240006210547661649126554601032957220580713205419609990966672628231082331340184015789923953474033865723986273275455759607217891917549455099475642832234915904257842970667434114075723971554479877768478254347491472595090511064156098608078044266260889629531168052470872155339807891961138092774494666093233228432840916548942109012279258594221897780511295427768476215389230294264189711422159060913957457648820682298375300026364370443245635649471462515892994035447136755991715457309386892714006594941630585855345702699109632524001149693773722684789870642155782921287321816051088136890721194822549606842850283627396144861911775254249736428)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [231605493601892367430767039972974228139548213892903330177604122584426046077443,15543011324999101658898212822143749679223999005909258072975115682365212814581095250436,380819455408833543547959816,75110144357079076757814538012160080395,231611346889465654870370092208373719533451060349765412416657334986655279266316,77103905656923706592079835640368347663,5040556491922684325423984145753546039837112849,3451269778765586925502369704124416232792123119871775805480688088431137,3783299521305050683868794796578,24339891873029890508270741239020068,19797889998264751588655474400475685,3451274715279258889120861678316554530256041338260029533871851315313190,1897312203586702273992843517812016313495274282703784261349919414139309906571967018,309513494981304259997121069,421295371390864626283388225211788255251120360968671908840726247982,421295371390864626283388225211788255251103436007197304032280361519,421295371390864626283388225211788255320455883501029735897649560112,3451251682433963018513516340934977363358797499208706427819044260198961,3451251682433963018513516340934969387017227514656931692434225267227186,36749391376205698677301,3451282951440391968684229707362377770627777131045218685609725110696502,31879811257309774592567,34093060229597429742136,37783489987423336544825,454573966659204268369427002,379611415068972046080719420,3644649025913052998198540941885,2456349906307326902423617059390,421287938664849875624142163251864835574542935775238952227391322687,2971192714266678324347779594816,2337507670063300966395765471809,2317705466909152955582511757890,231610794817164355490485283188766914495081065473070130914306094259560717924931,10385851606819492837555239128578628,24096701071719736882810317157218886,22068380863841420268078161786583623,28272154980699751883638553586781268028201525243449705329368922020553603657,233961328246998281195120574452382579274,231605493601892367430938706413046806760451476390355589814107034581749849832011,84415876746694950045612314105944193612,253908023169185268706937721962045553229,164842852383184686497463024529152031310,165507384894864844945265943631678061135,149212513704507774911643235339087432767595681555149286233225557384728154329298148774558288,1434214584138868703318294848865943942889393975220901624273088890123037966866181685643255265873,9168609846400750492813478274316885,231612230191651951166503121089759165094701832967846997949723348920377512213081,28272909946419579833018981047082672048305214592863881405939787986763692641,109625290238385477457649492281969434623558860061335,128285918066809520946887028202214570649,421287938664849875623562273091988950348654650885077200677572098782,10304305949216208257478206214159073,10304662521891426229021343541246692,5174360963117194438887455758878790776087788421,500936855043853420011245967674161800821638,421287938664849875623562273089994296919937801536923728964588845959,34387865828215995054984,309521759789248006552533898,170161386622325797869040726342818675599,1257849847316485728441354599323,4326823742584786023537666192282773117016521677,421299187353765319232263965896890236702751409269491060329101048819,84415876746694950044855696171990301684,15542781571782265028570768068426573005659851197387430663784390309722995709812793064447]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 96434434019270814233220309144478302459005904590389629934912970021050859146432739730452513859711828849140016622280870211113155614372615311448103665213249493536348834089849078364518274499359232473469850606140906799437985957110647177734223721728861938470822989713233934610933934587292345914910745129290778962694274690113622919345064723062349307149286928991616524317236851748596684661191455476000078431525850277658336026743834467175491322157520709690976819620015467171035788876275637990719131603067418531738252356875122747520386524620419346539632442829778655200198508426566541569654743380950912687380111228597957327047982415621613630882241489692248522119733328996816657042710388627537114218048508191393107721705671177329913479949349366853306755779735172901208562407321168678918006724564415365291036490833559667116987513271798214685081562445316487053675316495962589265332301360607567300726764634140432912255696310998573995705085645793785750659886135094847768444462129888343320408043683811502658658413460977122047714423349121048063726748715437498222019654287815632798193175525750705665306759156378562035339751363849208259693484751258794684679580124717873597768543080657908773683761106689741234504759114179810541234714377348360940376112678012924278147044311153489386708683456735360587643897703784502918995633024962947172708214642479741687710382008978117815733136239916677228007820830534984480046609202038784639157539693341183163929004701008306812298906582361947018681136985912751296003292252320393230655516099128206141256003309786813029745065761871804127128895992488677486143941642472531959877253883412476461486815442099884140715886895747126761311223797419657770042991933613699426114126163164660626111212759138240031328654574653232984013960397097082440463580955255323105668002602813838520182294643747880763518441475852636928111852854274608047219492416633834066069063189088686720521811573514661253342144867714562475537897363483312429383257461240749476488995747398086465192445449710213206988315847364819169414956939381456078206372063547498092001454824173591437865163094599831030619342217763679905803591846658845685211435231660249250772139216967064925777722850764222651194833725496703407437918269878887065076803122489454106802503236076643418743001490204487883108537888405482090496381576715011349846451901605299803955295887033319293413069600980505612820754351065838480269742195320594792349144610035593178077250660737371269227753747998638161479610850869770156883600686397941522872049541538114261007573101584478712310073627376983789990701644675003107950185737469607730467662627802062863397819792457156522956125989423182656071486640302690215269850649395568630081939962641805158544669788575098369526950710624416874898730871517917553356367423366598445234820243891395028791461247233440569739805459106245899578169788278092219605514032447750909584262777656413830626577821561175952621003683469724576171683118308226253104291479536656259128595753463579084264340416236870474539101557664407795463642180313299299492217768264467195726741697431593328089234976960120589300458779190920297106221525493904625760157466041350257984803426236882250685)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3451190793542450181108222141153237933801980176430501091107547693104138,10304662544862787635142154567597068,51426750325299057083025166412581126940721501699797384078212125,128285918037106216363040850162427182168,231605493601892367430767030982912147643466099044043451777407105843608551341148,51426750325299057082954379039305944448234594914175255588027511,231605493601892367430767030982912147643463439289868711662502226886988625230969,33832178438796863478068328027962490,3783299521305122719464814525564,1350360074794728724381456612206246799916160,28272963859738127861831725198932417365185627725840403297760065578410622081,1897366486871311009634129968046285752811052761022873920618773920948054034689735811,85080896194686101006411829217623588012,28272963787327690997554176233237452109050431587045257360566436672427703475,1257883702847082989287178288325,3451289524820274779974875563754606918888782590059867519662148885069053,231605493601892367430767039972974228139548214298551522250637531063371071798550,28272963866312914134298570381068190140024414617100172767554498750231526861,28272963866312914134298570381068190142020609400005757890987357706904321511,64474454428924465145944010310200114665,421299992195918419850889127225949408836631662034049957286504218097,573443834113007895708887817743119358073312685181526477712173403182820666570492131088861053787307999313407]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1191245478172274592211179568573179069200053767871648398876735603458548595329192371741293551678030822243178275470456077984888584292214079465421344654868764351921119414670438697639593684027283479966696051813506213625253276007487888956128579586169682960199965783482916976990950780940277526668044721364775101658892383722677662227188341650328640657397484540472093929948253679828437538052221596526542450847087857346488806158643749131405980245506078711244947306823636997400664805743969162137280269011704509574887364472853696058491429912871913361141408734701136213976658792895730958673794199697164186302509328249772082859539131502770494048008787998896865610407084996966670147621102132353224888812527413761092927381390562828661728757808403157060065039449433255032204989941848561545714097062114832202614649351965689292887637298552932300834471752011484341340425614825467930322552199071709052007747738145338640941595497417421722196665732181519995469018491530197167717213946649856139418759703456777446901220896044122828657761305980799815188868328820083224998022475486672814113043567300316868017229337903514599497539835179217972365645392113548843305925468619491103334740831863243572508885306292527340984572056373488401016589245785849994387678283468129405342649427254836857274944598715174007058704789890642976011063966244081429379832657458071641782448608855218984357203069943555270286864448389207733015056618867592109272976018880605435901514997390278650794154305823912860413742611252344406449495981556881705008693097861469022817417710940402514796170923196700792284956753537166921244013367231243904136610165997692642906282456282317918663161031477077518384083174516113669971010543006452687392939697406669303302999418125999223516011557235503965072306184285622661805501055240556735111091956307804574381808053199654219471728757385182786852829807494495835914568387878013953866981568156387338267629641668516559496071750927966898336921951276338796771662840973933124342088627357764607623500312054795583799365873774188091076166822158617902290635773373681093829532162837072472494354389428118173966386511935826503440797476911281292995333008286787804868793752133387847635304265602123596142178138909122228603592949252407812229370928261537958179964042773544784333879581947748744928360118142889896017893486719617979864388948891431503000777482693690547349723226645384109378932560982356019755155201642494104775963038196635699908763898748114375656550008229426513702454522618671987982128383186197920263209874656481339093216438804134498567022458694696975360725669604145914088397474283617277546230181473027159211206968064535384637701735446902795435206614727335912326017616780778245252482455061367236985231923617298705197875431926480193855560389296584243136896506783328858990357122442469026627627859101119962197454198750579278372359674876111845999968447204718046972215849)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3451289528837742496253027490323370731008129941110093764684014924250698,421299990822787448727401802216138539903415843513167421832147419075,3451289532052403237454439027410698444370952105536194109147511285268437,3451289524820274779974875563754608915083743772312817658650837411348441,28272963859739131585096204213848179824099771172463187881697593016647073790,170156843342766329897650121161314025471]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 7902270886666035079698140598657466695995888574206979265714749926550606011339286578120195812605056195011754400549762942658929938206338376281617058236301289228312991930440473541271388775277499670286052777067635350454352318161291881427334138904987896625981435533448662119470126705808695350421840541309443949813433838097793304736782627840815413806028570367728546190771729859552609174480782939043457480938988129983699189452597566861517973092949532163063421915311420109171921920009639571034383355418968109239251833038972392248098047516991120176252462212083616355620318196296112785789412285039580027188490857881777281391672541701366585912121846320062129233902097398326643023172416314552571839186582018014914201649680530176263428506064343171530580060778872710704058453103646725467069399597819231308908870658644113167510208217536217533918378199114375832631599984513181369784547814206306071272249651693114750929282360128908753347982179991347967985709043336863855719965839467849668483428932443117680285984657215311950301148720813173213135268377321529852857025878345105188861056957811241801260667228768436733353756500540575742182677004351986726510503626067187859928807908515466309747311452829536577706332545831331923651061904015376545174498779265978915736032604121516947298442144301366431713328579390134662373585176955728058854116357394757898791562946743869128397880370115546220060092579778570920681600009333121147210708714462715940135284254743056402784480757010739729288804103889364954736933164789228048212970413682093824007492225496496340145379698884904874309847026598789807220784294494433193945790436616499248996747477893751465422464178268224067675529454836655708960214343748735795963248544994466536527853465304095794441387950433786697526319522027735764948902036024102993168354262819458089147743399437187507109142086192343682425229121225257160748122786618139015894882198654340452656074985159145062032769696037922564237220704671141952731924307449620143362034551351322954775866922076674350161685322953709797169465154999997638766894610870531099875515876322620020394783029459532511446496694681640063639361040469934573047336926587574630571429562785431169613686925883328436296066272559190643904386275051653375488599692966402336787648887655267915999822606264402646481956788438825183520151859233530541593614505231263167509432352552074301996379223187390193059784197463611983684998142730055456061650398741295262367343192080575721580486897179840561930423668944178612046016280636754681951970324533726325805664169268949557120920852230637521895587714941820544261716103053673105538475024770935049722480764298833337646684888578657315473084185883204481892025208720918959080411144415635835985494679651935971470373261369305038273365287263500442736619148794337439012317783263646640117)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [84415795537760665108909697530328301627,170161387176930189171688992230809026624,421299992195918419850889127229272478826093951716309477136228335711,51428221535984795987231665309587224109303691835004486048203103,36602375933722696139105,33059303885329165893989,1524632498217169290331974388503337180479846,18499657307960841639601579058708840,231610242556107237178664872809444040116625439938001307403631901347720972910956,51427657640486404575608914210423371002331076905439384981913967,28272882951921334642524533385179826805828188576960122723826289035459871097,421295170008654671756575181774380117604598111327076659237063934331,51428123617904954463193597971797460430620168602559073781465469,6277841117842625402947151747297984538238100291387615265151,309521759915375186545492354,28272465061226046966840827658540990704135390367280433947737337327755641219,51427755732175102907147936753475898456563335284784260057055620,421287938664849875624142125138245654947775774590821551676205220230,3451289531850751329238634256969994172018802331411211602166667145036256,1897366487865445594278370359823259065639028153685341657630512115107795150400569849,231612119817627004842669159311280821190009356461385549056004957451885730513406,301051014244001861679596031]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 14293236032413897927640379815730379788347052673065133736223320973332078605774766990091855113229242904009891876537528483289086729902160133709528778470396134363036726589698438479185634829956173523448225128240363280712531526320892064756110098974293779634445615157819660283237229696202255728956288691113134588550653481013688397688786404739023924670796976007718140035095073598414068886579652791383237705079651634549642144924628227717272544442470410267369872021714364230404886951171652806417304191450465459835729738844631677091411872139957652458912332315723752297726054040901082058969417691119571385757185589465870518520471160700013223608972698811073960293247622951136120397307654281664889331942875875053389246233737414903305002321174184676039746673871901603381134704639966243289704354325652035096152513142738915891038134353689479151298433588898731354976700840023573645475963014029117536448899074509599587382620524856694858492970922413918880675932793758943344074965018009374078193530594563836186487698207086010393195129978174169778647924480913481035577753545364237650973247647404042305595069476036853703431989985901978963721602752390430819224383523146405957783481581682955441553686011074182054249150329836372904504731336757540159536432250045671137910692605414866023485360749838722499591764873268054042628338969908582473753394376435219090204655693593136964365174473298227816717323103256048399829209462771596075349600716548295827553859171020453911210822304174533416257971050605924846251740266395965326436726375074656230344926721820269509495008903443958283098824511626745971261283504763579153338383255823249558928348538823216129972329202739892756627652343692052246404413514337989766955310899853810901978373376505930233804113828900538648409905574178702290988519259053625321406467159554590506507078181318667058053702382105733648753393467961538418114075139066016539973540805671076552745329003240950128512642177261266688484786931255988207174978884573443965520599500295097315350462504323735969168107292742920647154867315094440105259172242971257472591851721542557436888948696042802595334199015816151548651281806372509783761075223822160925949921458316324591581152207134501471288421333137896896591527721433853480078750372315806973945215261885173497101347375191319829493801786690925920728898473301403896711361520709606079894657598891433369696288871583432440032733587620316285234413444581281030021243659729994409568772747704092655464036165223140630799317849532553520885408919749221144040192586055884946830259258397290883657046265030996763332534447962094109656058941777404314629895313067996006580095323466657929440670590180443183130154612172331564435267376643251365639039665976267972705496857431940995894843043221949695765876171133456889153320420080045572999104398036294162919350907645821355553072201767367560280962915798210273325817980765346977533776574621753184984881774937155425892699611102)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [421299991680999918119950470821532491701482523956865141165794443842,3451251684643919731022140607373098917745581144287964527557362628608582,2535534551182082510254181499463,421299992245033111888747699909120968622945097055655601963927519816,3451289535065681885447171069126643213554077139668245527404914689360458,4639055955431405623320405216422988190795317933,51426750325299057082954377045464010185937599238470228922614502,85080896392775852466333774888106902250,3451258267465642554905456859439531138716655504705653702260193800143595,421299992073426543693537534341167714763367272674709482321338090222,3451282953047354520899252424111317556427849327628671007180300043076436,51428221610815506784839874691840333440181202222605971296797526,10304583293725074771731227631076198,51428221595849730018571428809434600753166464101329222056723401,421299992073414559379888402594222337789161915170567736295724860362,51428221535984795987231657333245654124751917099619667055231948,421299188261089490795696702825025281730893420922274904389819745230,10304662541230402149902887970325455,272037975092747905303888850,109983440222614745822390717655264874065014176007126,36749301304219056882647,421299188334685194986873821629069442343478305286536201366791963609,51428123564033273360357850955350535654281618356531572281099227,9168649468946111891971136759841758,1372170045477937698844394238300967520224224,3451282953449260635546712733504674096606422364052415563343484639167459,28272154980699751883638554684200955583440944128237522151336068150666511332,51428123564032907984948518229620984733073439285776658297963495,51428123564037292489860510938375595787571588134835626095592426,51428123564025600253743520698923207763258388720259243654956013,3451282953649956191713575507060965569316317589117991189181176640095214,3451282953449015436260174191287336761082078314583036565083935262819313,33507709397909322960942432741180402,421299188261113437500024369669340049106877477219551966844536407027,421287938664849875623874516191875603472826332036393163618385839103]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 13476266507974618347857720560826873131203531232974339067012327738791673452290217408349721220094805960327821973791270356835599312138808738525607533313725856085610732750332256403015960196361663975784010573184218285725423053981347185928509074737028541974316313112752924144824152512409085220483394036089839273955175690573612325205962744922228728507541483698552811187847532090193893634712562273709445533390137227312648321545488910139927214269390532662348000446979118819109212933450643146534031973895801182214086395413074867493889279374271452594054457382484550205835160988897217713298340439765920277677980604013570949496040048555088174471358452074150214659602332764792401750577966352452083096617624190688150849712615012060929384835564630868767627903388959012901152037701195694909542065429272455154051085382190348435054577251254579436238392240356271590085188834799072758465774125140235572494105076190443406017114743200688509124177367234164591234776627381938147489977454080103692477462493105275448723215837387280382019794444544575681022812815385522122211694620958116391143280586473253703976945767219545903318075385829348099926380131372282875570852564298155511631926246896910397603625173718142882687808636767899112430517178734389560139123156962397784838011815764431669823740770977827433691471579833681074478967784511678547039144462487112739829869224599228162338534372787401425963254494607297698279434957546839272053966651550405126175177905237286276494134002392716459502086900485792638525988631094455622364809546906221151311637950571518459730051995409943911402355387722115251848418816274918997875548629486547513584561234474875816017555053001914507398424882615426487290551099670792240501684180615482605598067607177314448677976887313181152029028378672800696298082468540876844320096035961103546276279796895148376654353932927543135325231304928569247148057832983462025089913006138786946210718038833481059646484991209126276653225772147152573587568390320972273406300148990135057319929174618233879054752484497850735522751882288527771089559873226901730313500110030393381116795941841812977692058082353007554604629391088686429067224044593933114472313915526588905710512894701295113021051654971643998208017266598951202505460888893563035867693482812917511290784734401355517648781759727701099503427331425817459858821372415590713675621804126673918434466772265032523840109870271746869568416886141917319889346841333444844529129626792183689870822970327487108162609976659053478084643787559231367722055869392263850006795526883072873882983685505717184858110160825470840680207728083165178471296095855585191806344240085630553288258493527289021799891753144207267378668823611911958669501048341019740002956998110473125665577420144168668144352559877245275112464026828411209722846651703879753394069783423293819359188578050936010312425874353639324065435156503213882807558645845325616013894411892281287303828419560926710551419287481718513173684964392507430315977299789816)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [421295371660634732424521181996388209297687696000665540482147730432,80427868161548708308123130699107320834,231605493601892367430767030982912147643466098962864289715566334733802478846979,6277679483068732554078890713326157021145299752888916952069,3050424501049644292008307180551,28272963882775191713437318804632735217015628257665918472364592019142525964,309522350517445710927610896,10348787271748412348677206288112620597795898390,51427240738838641818362316632103845803884112293852226496939035,24990186706874328769009290004022308,421295170008654671756619794162453145682437673066266529439719277608,13471261718412845546559947063283918494025335851,28272154980699751883638553586781268022883720616439051716614041368040621100,6277679483068732554071578985754058882234998048161138492461,51428221709593652794732620514849987884852426981903948856607790,421291956132566153776024097850195191890481449878502850171902018616,51426750325299057082954375051297250363269104010538246753502265,32690121889193652547472111985751341292269321348078813651827808648513242243,2535573237251032049355504534660,51427633057697103485910056368942796314467632921215749279630469,28272734687024206329896517095991570840875638058085672878222764653058901128,214005550966275606895314067,36602538098514862851220,281713662087026933195392149,34979134528229899420822,2495973667679122206547114378391,231612119777203545110457395333431019538937386115186558460942823335542683255960,1043087760456929115913386388678421682327646988962178099681869336729758680909773299720796292256,3525793483219680904740319937698,3451278006288422577377295198636810349529420266039046586766953271968933,28272249348741413289159524925885803383000724289607934668623746555062437033,51427608537768449631688322635390361878088180791364695863772330,25317301314020118657693230816811792768497760863547625845348104175041731315235950609594,421299992073447495781010310165403082789129093308079269770274194619,29856974740725743968921741038109884,499305107032317927720142018,3109858921414632362676747093193,6277847101595481026653409550780210495846420494089355969815,116206239488630587049294675096336827851464676529326836041008527144246734432817917989871900934875432216,421287938664849875624142125136251813023449639792398826207217370396,421299188604404402506163646369882091794041698373798014542479803677,51428123564025600253743520698923207763258388720259243654956318,3451289536069748348102645556303585468259671586120904417634020162979110,9168718792378057743943612610037031,51427608537768449631688313994434546409442211521430451678790952,46493614582774780122341623710171435279479975052381414026783611964405761321,287144239879220356423263423633149576495,1938474340153106203218856338256224802456881,231612120033346077521255904314491375749143508876149650810893268587156123600178,34015257219043031769089004035975916313493349880772385117922334334109271347,22828256850133997282242266293040610520655483834610512340663922029708163499499512055095,36602375751213969360185,28272963787327690997557174870337160748697299607287663769625497325213238588,3451202313078785801899356070054417363866435584223995968809528227448125,3451287890565264586681834123961614342432515388719952101400231132710207,51427608537768449631688313994434546409443392419430084169876800,51428221643751907906747445872585333407359339734139445846132033,51428197016056142133009923599692972128169754369108678540182851,6277679483068732554079555327324043434009733432980131464516,28272154983991162806396720654483191432143660235694026909678232516678174085,6277679483068732564970584910817497258881614682523832337807,6277775265867002938113172948488881752388028940643199796625,1897366485656172237498532247913053376763066564392833725179334579532306665977071007,421287938664849875624142125134257970772250513780551662238516037097,28272626787994351614556747645964577819706877706187198813027502219313726975]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 243001861942531278034333642992959055059443874282600488943852353263877535007546470411324698372638933466965619810551078182870741102508088214798062249353068912767692156902759850159520943018975312190211661353294068551728532165081240076301599640658596087871178098604084451689925239993509838663691890481285593189258185797006819429498602236765051331075097052249426022413608833732710585976010477920446632502243694416310922461776452487635251147403198943591792618293650417958425646445339602228140910052485851282231809562832470779234747993255462423949186799150826153566040455912000391964474490441808642278922576549682705400860306531629441148850890880335723058000612093013846732501631353902645491788381055101999890577735863821291558714550060536796568201567980351272948781607825036802922098651567984958309065525682281154839413862634671599383360294610238993718501203200211264712888923588098187991482285844983425490485219371355857136931620599302753359844536498960743690932382928145214507976375601771782769143715765248251830482115769302156577449424004522407808864835801519224150508404191410585523035454585726936286485096301554603071639559889704716173344744436321492554658865013398975001713833370722139811516547625512240452497199752274459719989288458576100310284662271790455751967860575446562854545962936217229506729922356233987910890860216391040018034796313722827539537153928658124039700000914848910542366643373567467732319779703137141942508618914315686718197766015294686799049067002781052621686214102218432507031602677537753789186095806368313925829062784453117353475068272946278403125075194230680801944507343361345427789512758370216514689667097375289633280385240680965315506701838450689599165487636252083776640377178611257464985442066612135061971825256732343143467202184038827708636213884320560357036935111229996024667888113298799967906716938877823811424664186388701193566808291682154986034935487761068556781109295164274066184716297777477724526590054852557298875059475510014426791892310636398344848653509871327045302709252676058141687231660447613388627194857063567325500188062058207722742596658606736084155701743368231398620575085463320380815481172277611794348767418015373491036816446221006544295384681007274592114705418111306020696150492006830832079254153458685269045294041493193834583425530892213705936348873047245139963377268885299905125192030688415287696764191497765174950369317490205297308611366510069744755070431470964191816323440317318126398937069623726401091449837043927486138152334953698889013058223700201081552366253847975744189382038520512248488072910226587727206712956299433771231690194206057087541356040623071825153649493227496684195213230175961907961282867651948801489867128079099634588983611006968680506670192524322845361350716782408510497083261179767006409651812368908301804226960627294807300706738418087189466540270837363704264934013922299573987231712569644894368385267362830021072152018949361707651738892783716003669178514549638047488171333804196426074248714300478882752124506246531305273339339119403690629875126520080605978426036105066526919943325978)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [766318296273038641854440823874827662025412024453744585,127329866343656988278572152788334952863335579606713969915176247727918982532299827257984995,3083080189347908279324584671902290136342377241420652278881921062821168212236748784,271415981304940532775878155624172336446503734438316270683006158730099851970554,12550423243726442620338021011416011794164036618333518491600919266523214126476706656076803177629695]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 8147404721988956479478836010724848841557943496416516458858070319925935397559762541382920989288589072358343751873608964656852927441722451198552496122044529128808377931779995048597164245509360602134958022819810155830835238104397836368817962457091766258203007727009834123611958003013942188504959376881646081693187861228054814908408821331570666104191388927212914117494023976903742434278564388406695613017881801365964117725752997845801534100559417306485779461270604198112806738594776563784281689497432587874341589021083935782843010039999928121906774419593866710212958154594816116290453680079039787862756261398184344657480735433316475938438065243903253045403972574860015245969096624578065162354828999503302514820299899119505781094320784207142030571578689212911681172605031461856785081837591836649727720975212221315348382826988537874847020644319712863837709009913977941444774575026874750820914510062621825755869935027623987729329979497263254651892863248677407492275568091405619377237316127286824172753546297271273132399808760251057424025498160073667650580736043265007652379662943655029986669641001590022700851854839438448939412798787423849115982842243651095546309917641645428555129668111152229597913193363986315929809342415995799014668384485609669668032832595251362930892058106158988299142420902104993172950474693113197005468704541102079128236799478408399815623297112092343787449777703298511086605187473458086177465562120400995534013249636246773357380050841148272069755901622857601273964991311010198426663619504792297527028512535083826214355047636536702137952643145554961312742408801807166083161739506931460192610011339443060137636485289663070670445906949923242857924396204279931979555475875483792309261309366596888497223580884293771095337581160904240918667915849669989292426769915501060655293150000193785811817936168532463618521099939635180654364089827849212789620671585501747821364008706769255293772872252524355780637570633262337839096847572819346216418658528040904915745176031705322221763189892012098799350728308925292260634194879118316082508586117783519816252536417835036981102370108906505156679112818988799310439969538822761939578186153404496353120281546140766317166721947415553991034840674853665785839766835315594540310165885150297301976190520185742439347380211834350565646583021982569827429186798133498597607267909601773445935868334084767003216436599704357308542843043101996864127149696371746083584619914059354059395393501113207636824490933030602473268385072267062302296779183370627006387114118800779257184232661124555005306293478493397476537171302684880260717551204704610879177450856441404221174139355138889376518270003319792724246167965646021619976784682601185377402824099375914246094259275083747151069678371199301875779062899912173530294257096)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [28272950364954248787223739693982607075668766711791123642639656070044108821,421294165672377009887652897264687056631161698444217214316604999718,28272640305819312057481557213424166890281768195425200170156049151885756457,421293964805121477513868454516102119467919332597212877719935567914,421292759601588283271161798044532863595967440944967540625309091883,28272154983991162806396722847181711339777979634958126046517476777180186670,301051014280030657893320753,51428123456270180570344727052307497027226257976165423410759847,9817805463241271838535200971606284,421299991607440132158387805620331834398267683143165540155679230287,421299990822787448727401807660656410895926415499580773077386971472,51428221703603322735704239162755876099672578574539408771303762,31436639010990706182484,421294366539632542261437410793333216747589425274838195708919466325,2971192717808579287289848711510,28272963858092623353610241398517231413595229466336811965324537458852809047,10304662541236600490123030164851032,21614088738214822616253009168498134669011781032941745630162398427884960527016906377561,1644441127735943058672994666559974536595802,479956242719760796774648155,28272963839990667127708454730435909683423834023114833641838653791133419869,51426750325299057082954375049268979679037431729923079090915680,6277679483068732554071578985506467245976176893287837059425,6277679483068732554071578985506467245976248990467514878307,6277679483068732554071578985506467245976861559181674465636,63078595916648437047576083703376138616242443682894298122996069,6277679483068732554071578985506467245976861440432271182182,31585842473707162341482551047653054855672974250321317203696190036380436839,6277679483068732554071578985506467245975852616522480011624,51426750325299057082954375049268979679035070222382882236123497,6277679483068732554071578985506467245975852616522480273770,231605493601892367430767030982912147687028889042417662388427829437863543359854,3451190793542450181108221873386385256943170748133112286100509103376751,5567650274705271967474362177709957345587601024491727670620869578312048,421287938664849875623562240403611481530715744209504847695625013617,5149771101364437050657023443861153735003721066225012637289430880536946,421287938664849875623562240403611481530715744209504860892986001779,421287938664849875623562240403611481530715748046535727809769163124,3451190793542450181108221873386385257348818994614301623835827926649205,628634167647026007160281182111957161883093816889696550927117240694,421287938664849875623562240403611481609963255144801330546225367415,3869173634674781660410340227227721278005956706152416316514001679731064,1897312203586702273992843517815010565465454043493736407088066994694106846008494457,421287938664849875623562240403611481530729049035141121883763558778,3451190793542450181108221873386385256699732369695876070480590234634619,421287938664849875623562240403611481530701237099723541732557506940,28272154980699751883638553586781268028201768681927281714078759007594269053,5149771101364437050657023443861153735003721077105787555534877387311486,3451289524820274779974875028471368665655570262090485517647270101567872,421287938664849875623562240403611481609963249536774941764221847937,149709836940917561553798606066290988907880743501689817031469619023416154834752363584997763,3451190793542450181108221873386385256699732315286835454155199098046852,47710020520117741335799689543502661081077068936707934963351186808931010949,82964454214353441707407864596098025822454706307487480507451782,38874086615917997701013653238217599179973950667857800614700701833399028103,28272154980699751883638553586825885854146689775076479391159365869434227087,710909395513086309268029641239824687132220934927679647361809566100,1764200485189883399050590451409749647659497888601315354385634214330973357199130979415255107991,3451243455313254247448364359150144986867328511405642572137709697943961,25256592911138064624226997632223560796916754367167819387668640779196016370960791685536,3451274720703361427315744916047507973100611232279992790966441455045027,421287938664849875623562240403611481609963249536883032553325250980,421299791304142958823250462742301042176379137728300069904693774759,421299791304235748466167593094718523734918984699168581707732273578,2119690012967041721734450170415945678330010781875062802881649332517578695049660844,135287463085033748931292520870033184544964226303742570930539132877642363157760579605907886,231605493601892367430767030982912147643456791040271565233116364026397403531695,421299991877255130149054628724353918313922339667369146248409827761,2535607095438789163129284381106,421299991607440132158387805611690878840294193746261320397239536112,28272950360011507641839376372545856488318443949535292402646115396017375743]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 648294924886679510970242522888065119679139701710000133549504592105455801159372787863203929474221620649181329345468259611025757134777697932551975389013975557659270887329704630190399880176855737401771650246883578487470633062119387681479835431314367502540974371298212059034998728966461290178014884774997909724131969108951628047295258883450786620309804610736765636623178100342221483207095910635037368914854317593535049788343955938116480617218781741555303117292753665008414187820656044104193164461779483494644880618500882048057665119512848286332736932445238118550760714378364025650169894327877953930942013160725937462338234622116329185836581185280719872118558630599542534139634018523556833539754546000804479223870455454223065177687638000411138638802587917006256206264450922936395570780854710191907300191555979294084471471888924892951853505318391354461060475867113428070426312054294841542885698143198506976910504344259931953828233014145527345189330120789442202325732346037625664772592693845580822991153715768935606741873039441383117348190989139449740259681227894841014597315885321920746623702489338961387014376402511705408972589931841718015838125812536223755182376955388533773956106094304030251832941941335318681667987736523072643499524475875382150936237823327867511777865268841742177411151951061091503264318424125633617235364931752203624279453515262313692163676300541753311238668095172336139507875022109299787885184416077696531595951857765549602368943136047766156716859046952491963616563817738287205713801357604628211008898739361717947686789188260892177016545756702420761119420852201772174879226354254519672546248885936113934217532301318845570991720187282100203124498294219820830500991472411308811334766454308586860672652526761671481558068016479137182482379265954819972175512986897134483934743613291775856845091890102838098800654282204822519326597174587530347837689846272709701365327974852045592489917107537326778504784089173691233940784600828185506000836277679373252273157027732434634762068575388810315593612888466875878750852870005544243766775749714560735558288190066965229409517563582465014211642104150728140067957521945264004066415831724151407113303204320689330787355148880206202732023535501647400659547923329260484223731071765191563517137671383452414304551036905119616849972963410322175917166759286845303440709453207629054297692601991086682601705689084665316819421435064531879306078396426647033893307344923986761426464708216793319964564153782304282689122529597572883247124102463461386435759997659787350943514668076814051895653038373201324990376333800367436958047795579843765084228929738700263319330328178899246784071105395681036293212180637135563909910797189818759117734589300281749773929993955389470712691745775436536740755755244642333666992612898741620328129892486968149280219540710650894405973684035170764780300981556771739186338329837677362414683021972250905341397616908840389797352243392381250407490802572372048772563282135885572334203121514897316243979019515650314634125251855685255586608225670475056627219454355043946711193479139420557534198097351525094134211795186662898013903147952691915659443798008063747160014059339431675833823526869555017351809396451214622956)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [766329988509155632093893182184953141132017921791281916,6277859074216894041410114420562183414686969989302246624160,421299990822787448727401736873946370319283472617399798401212533702,51428221592856574665317739632953454215763516477076071231966174,70000468027283542256965057366596503468427726210875183194260670973826101699868526952043768093934013423,8544979007736087521105664688242420735037873956802751988302131730353645111917009600976252277017599]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 24474316809030790113045024327165340915259703633605236091676704665156201951787999479327156015200985784329521974708735060800337939670445236102264524587253239294642709717968240707952098634108587132899595278369578977954234608455395595712728757438695287821050512385215240727820410441222027036403526729895544400044834070567047484193921246806260458811044491341134350099832035123666159773155039186259443736018566788003397094125487830892357530525222321571791259986283301574588089084068131759259941859329254756573114124805140502426320553228385268736126586346000663736686342510767127797599307788457412044429697872548311019047566456156863623879341390218620752887918939157789828829427874720767219177897688737671946374305145670886515460815736778968346373048054990822891632014902626036255409671862151489965703274379897785060426046276022472504689353899425093919992817896259370226069918075251740532904725176119039275972322894241018913063058622250903207434946192490119152226122915872363440926197299197113526037838544209162228054516233020250294782144142072619102700281203719157926605349057132606400619016263415758342087821808313166243149443746854306542353905332451669843253997345084294900373045641600909861374462297387541022912352728586986736484313006321634798574316138907500640884312817441194102475312363588776306268963822682625917217392095474493948384241790890787100476909494004578155487667147298381817519773616402683423911545976259522448678974967100918366020693227011015471853894940050266171320037662912171981271982741347357012339793298323315382399862797983939662073136917811114719901612120578931340966059450292594761110716478542503815485217017682556188055975561604658726962169906574755244312487565712773337763509053350341940062083093201395388230679913496559462195560726837757261385231207782268107104455418637997393338836491949721565753449041361361117766708592222904984626866813622532883058868491147369245453481133497845765851513924570091057206401934587916333686599830388519071941923682077785284617057969973543300028158854598857211219535172288441780438667710515546814507939199175634796163551677879426442460693577880947585880263232133592977767628804853371746348479568176543617111137327685625688824542225195662849790051643385600656322258562234041244419290314594685622762722063537614645374764456839965898529516131490495602805644256867024197957765437694893618155390795610574630559416962821901600784041345091830712301817880996266591169242133084986335051079680080976014908010161090035135896718543792941978169746792957614750422078224418161425554058951872653131595825619157957186345338667198636155724808030934232510003754078743242408743502819681202135055436552360686047848287862636419150133728354581462207257546027914136292072391334270931436380153962671649150166477341115792)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [93544713900517412335747167252100516050694176689295]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 144 s30 19456 (Replay.Compact.unpack 144 19456 1983093102686642216483198105467291949635987351108392295557391052266478611614404144375766027530344264151023718626382991470659753524743347972620760874256419498781684541642430254322015327562226900298022774444953937196415768296538932477837706824979654380551048312233741184038117493657264183802661460880079600402763503808728001403963398887820957693610565353843919126812858952124898060408050041244937257221138684645467045244934830187507174353906634487932056717326206876568501471657281617921815694865164752817413000074357094870751469400470558175194884168095268834556407132104614173719856278977303444816784801996757864921839475070842816186976691746134146358164287304714335698395668037629162854990174907495688049396837818125595019942966522537517376898452841987608238080242774448)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847391101043935718849045478990716655867329437235150848 := by
  have h := step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))) 19599
  rw [show get s31 19599 = 115792089237316195436627847391101043935718849045478990716655867329437235150848 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436627847391101043935718849045478990716655867329437235150848 : Nat).testBit i → i=29 ∨ i=41 ∨ i=113 ∨ i=124 ∨ i=127 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847391101043935718849045478990716655867329437235150848 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847391101043935718849045478990716655867329437235150848 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847391101043935718849045478990716655867329437235150848 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=113 ∨ i.val=124 ∨ i.val=127 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
