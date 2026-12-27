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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 1105927)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 84122371432581) (.fork (leaf 110511187370117) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 7379454317793297612932) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 15944059559941) (leaf 24740957921293))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 81000834017446539126980612) (.fork (leaf 95117487743109) (leaf 6346382602072256233604)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)))) (.fork (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 44531361882121) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 97316510998665) (leaf 6493974569610265067656)))))) (.fork (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 82814444134824463330082835) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416425328771)) (.fork (leaf 98416693764227) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 29138736029715) (.fork (leaf 29139004465171) (leaf 46731190509587)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122323) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980840614172431630340)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))))) (.fork (.fork (.fork (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)) (.fork (leaf 7822230220957683957892) (leaf 1237015))) (.fork (.fork (leaf 17044108140563) (leaf 47830433718291)) (.fork (leaf 47830836387863) (.fork (leaf 47832447000599) (leaf 30238650327059))))) (.fork (.fork (.fork (leaf 47830836371475) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 31338296188951) (leaf 48932092846103)))) (.fork (.fork (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 88520954929301) (leaf 84122774184073)))))) (.fork (.fork (.fork (.fork (leaf 119307280507029) (leaf 88520954912905)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771))))) (.fork (.fork (.fork (leaf 32437539397651) (leaf 50029725442067)) (.fork (leaf 50031738724379) (leaf 32437673615379))) (.fork (.fork (leaf 50031738740763) (leaf 85232590957989897410068490)) (.fork (leaf 120407194820755) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18143888236557) (leaf 51129237069837)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (.fork (leaf 18144022454287) (leaf 52228882915343)) (.fork (leaf 52231030431771) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664234464075638292494) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 122606352326807)) (.fork (leaf 122606218043535) (leaf 7010483411371519295630))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 18144022470681))))) (.fork (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 18144022437905) (leaf 53328528793625))) (.fork (.fork (leaf 53328528793617) (leaf 18143888220177)) (.fork (leaf 53328528777241) (.fork (leaf 53328528777233) (leaf 53328528744465)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 24741763391523) (leaf 29139809902627)))))) (.fork (.fork (.fork (.fork (leaf 55528088969251) (leaf 29140078338083)) (.fork (leaf 55528357404707) (leaf 29140078370853))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))))) (.fork (.fork (.fork (leaf 29140078338053) (leaf 55528894341157)) (.fork (leaf 55528894275589) (leaf 99517413499043))) (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156))) (.fork (.fork (leaf 1368103) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 31338833174565)) (.fork (leaf 57727112241189) (leaf 31339370061861))) (.fork (.fork (leaf 57728185999397) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 58827831894059))))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204227498147))) (.fork (.fork (leaf 1417261) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130304007577765) (leaf 6936768500368374268044)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026049810471) (leaf 61026049810447)))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524477583)) (.fork (leaf 131403519221927) (.fork (leaf 131403384938639) (leaf 8781505959783715651750)))))) (.fork (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 26941189333009) (.fork (leaf 62125695688745) (leaf 62125695688721))))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 62125695639569) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 132504104607919) (leaf 106114751766673)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (leaf 132504104607889)) (.fork (leaf 8855234388183685070992) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878437923)))) (.fork (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 1482805) (.fork (leaf 31339638464533) (leaf 93089501971846011145191444)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (leaf 1499191))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 135801968320663) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897)))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 106115288719541)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (.fork (leaf 106115288703129) (leaf 136902151184565)))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 136902151184537)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 33539064504365) (leaf 33539064504349))))) (.fork (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061))) (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (.fork (leaf 68723570745373) (leaf 1564735)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 34638576082975) (leaf 96114251527134608588390430)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 140200551768223) (leaf 1581121))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)))))) (.fork (.fork (.fork (.fork (leaf 9445602264933327044768) (leaf 9445602263833815416992)) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412670172895966150788)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 57729796874311)))))) (.fork (.fork (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 114912455614661))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 6107537483)) (.fork (leaf 7181279307) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (.fork (leaf 44535388921869) (leaf 51132458688581))))) (.fork (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709085556881) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132506252353681))) (.fork (.fork (leaf 8855378520966094717072) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 51132995625029)) (.fork (leaf 51133264076869) (.fork (leaf 51133264076821) (leaf 51132995510293)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 117112149942421)) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 52232775721031))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 122610110881991) (leaf 135804250415303)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526963769431) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150562459341049888920) (leaf 1794139)) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837)))))) (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 123709890928845) (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492))))) (.fork (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 53332690034775) (leaf 53332690034719))) (.fork (.fork (leaf 53332690001951) (leaf 105785658228184424664121374)) (.fork (leaf 105785658228184424395685918) (.fork (leaf 105785658223678075989245982) (leaf 140202833862875)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690018385) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 123710025179345)))))) (.fork (.fork (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 63229100073059))))) (.fork (.fork (.fork (leaf 63228697403427) (leaf 63229100089443)) (.fork (leaf 63229100056611) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 57731139018789)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132901) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))) (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 57731273482311) (leaf 61029942616135)) (.fork (leaf 65427989127239) (.fork (leaf 61029808365639) (leaf 131407277777095)))))) (.fork (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 131407143297191) (leaf 1908841)) (.fork (leaf 62129454243941) (.fork (leaf 66527500755045) (leaf 66528037642343))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497))) (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048))))) (.fork (.fork (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (leaf 59930564976683))) (.fork (.fork (leaf 61030076801099) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 138004616011979)))))) (.fork (.fork (.fork (.fork (leaf 130307900137643) (leaf 138004750229707)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 59930565189677) (.fork (leaf 68726792478765) (leaf 68727060930661))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 132507057873069)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307900350637) (leaf 132507057823949)) (.fork (leaf 132507057627309) (leaf 130307497500845))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)))) (.fork (.fork (.fork (leaf 1957999) (leaf 62129856929895)) (.fork (leaf 62129856929839) (leaf 62129856897071))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 140203773485287)))))) (.fork (.fork (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646))) (.fork (.fork (leaf 1974385) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192107241))) (.fork (.fork (leaf 132507192107185) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)))))) (.fork (.fork (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701)))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 136905641320629) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))))) (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 70926621024345)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905775456473))) (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 140204713140467) (.fork (leaf 140204578857195) (leaf 140204578857179)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 70926889492573)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131196))))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 140204578824415)) (.fork (leaf 140204578693311) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889525345) (leaf 70926621089889))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3293449) (leaf 3326217)) (.fork (leaf 3178765) (leaf 3326221))) (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3375377) (.fork (leaf 3408145) (leaf 3440913))))) (.fork (.fork (.fork (leaf 3457297) (leaf 3522833)) (.fork (leaf 3358995) (leaf 3424531))) (.fork (.fork (leaf 3178773) (leaf 3211543)) (.fork (leaf 3326231) (.fork (leaf 3408153) (leaf 3424537)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3375389))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3473693) (leaf 3490077)))) (.fork (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3440927))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3326247) (.fork (leaf 3375401) (leaf 3408169)))))) (.fork (.fork (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3506473) (leaf 3244331))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3522861))))) (.fork (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (leaf 3506479))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3424567) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491)))) (.fork (.fork (.fork (leaf 3522875) (leaf 3244351)) (.fork (leaf 3326271) (leaf 3350935))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3227973)))))) (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3195211) (leaf 3244363))))) (.fork (.fork (.fork (leaf 3342667) (leaf 3211601)) (.fork (leaf 3244369) (leaf 3342673))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3359063)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408215) (leaf 3178841)) (.fork (leaf 3227993) (leaf 3359067))) (.fork (.fork (leaf 3490139) (leaf 3539291)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151))))) (.fork (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3457387)))))) (.fork (.fork (.fork (.fork (leaf 3539307) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3309935))) (.fork (.fork (leaf 3342703) (leaf 3408241)) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3539313) (leaf 3359091)) (.fork (leaf 3252619) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (.fork (leaf 3506553) (leaf 3539321)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869))) (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (.fork (leaf 3539325) (leaf 3383707)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1105931) (leaf 9663807495)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272)))))) (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 12482723847))))) (.fork (.fork (.fork (leaf 12483354682) (leaf 647175)) (.fork (leaf 1105999) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10603446283))))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12482723851) (leaf 12483387450)))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 17046683659))))) (.fork (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 94567664025616))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 102264245534736) (.fork (leaf 9664323600) (leaf 116557896908816)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 136349106503696) (leaf 139647641436176))) (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 139648178307096) (.fork (leaf 94568603549726) (leaf 95668115193886)))))) (.fork (.fork (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 10603847710) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 136350046027806) (.fork (leaf 139648580960286) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 136350985551916) (.fork (leaf 139649520484396) (leaf 98967723868206)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 125356003328046) (leaf 136351119769646)) (.fork (leaf 139649654702126) (.fork (leaf 102266661453876) (leaf 12080242740))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 136351522422836))) (.fork (.fork (leaf 139650057355316) (leaf 12482895930)) (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426)))))) (.fork (.fork (.fork (.fork (leaf 136351925076026) (leaf 139650460008506)) (.fork (leaf 14227767375) (leaf 15033172047))) (.fork (.fork (leaf 15301640271) (leaf 16643981391)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 136354475212896) (leaf 139653010145376)) (.fork (leaf 136354743648356) (.fork (leaf 139653278580836) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 7 1 [5, 3, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 14, 42] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 0 [9, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 15] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 8, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [15, 12, 6] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩,⟨(m.upC 14 0 [12, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [17, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩,⟨⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 31, 55] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.upC 23 1 [31, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),⟨(m.upC 25 0 [27, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩,⟨(m.upC 36 0 [37, 52] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 11] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [52, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 58, 34] (by decide)),⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.upC 62 1 [60, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [60, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 3 4 (by decide)),(m.bitC 3 5 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 5 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 8 2 (by decide))⟩⟩,⟨⟨(m.bitC 9 0 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 13 0 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 2 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 4 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.bitC 30 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 39 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 42 1 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 2 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 44 4 (by decide)),(m.bitC 44 5 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 52 5 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,81366276542478,151735020720143,46182978195472,81367350284305,151736094461970,81369497767955,310099059052564,327691245096981,362875617185814,433244361363479,327692318838808,362876690927641,362878838411290,433247582588955,433251877556252,59379265671199,332092513292320,340888606314529,340889143185442,393665701318691,393666775060516,94567933251621,94568470122534,367281180872743,376077273894952,19596021801,23354118186,27649085483,57720213549,62015180846,53959954479,62015639600,57718050865,62013018162,160547220000820,195734815412277,230919187501110,230921334984759,195732665831480,230917037920313,459649822396474,477242008440891,512426380529724,442056560644157,477244156055614,512428528144447,512430675628096,512426378563649,24430153794,28725121091,398961164933269543421546565,58794086470,63089053767,55033827400,63089512521,63086891082,34536232497912903700556,178141553659981,204529834561614,239718501879887,204529832726608,459650896138321,486040249208914,521224621297747,459650894303316,486039175204949,521223547293782,450852653797463,521227842523224,486039173369945,521223545458778,21745864796,25503961182,29798928480,21206896738,59867893860,64162861158,32174977212080062009447,208931102888040,195736424386665,490440443531371,543217001664620,477245765029997,490439906529390,490439904563311,204533591281776,208931637792881,490441517404274,486042931925107,490440980271220,490440978436213,34536448719079703908470,230925093933175,244119770468472,261711956512889,244119233466490,525629111111803,543221297156220,512434432610429,525628574109822,508035312357503,525628572143744,239722258862209,244120307208322,244120305373315,525630184984708,552018464051333,521231599505542,552019000922247,31947657352,33021399177,31410196618,31409672331,31408623756,33021464717,31947067534,31946543247,31945494672,33020809361,33020285074,33019236499,26577834132,26576785557,22281818262,3664450022650534889795930886295,66311590040,67385331865,65774129306,65773605019,65772556444,67385397405,66311000222,66310475935,66309427360,67384742049,67384217762,67383169187,60941766820,60940718245,56645750950,302267762492004626020765863,274910391472296,266113224183977,266113223659690,266113222611115,274909317206188,274909316681901,274909315633326,257312835670191,257312834621616,257308539654321,556419732115634,547622564827315,547622564303028,547622563254453,556418656276662,538822176313527,538822175264952,538817880297657,266113761120442,266113760596155,266113759547580,560817778692285,547623101763774,547623101239487,547623100190912,560817241297089,560817240772802,560817239724227,543220758712516,543216463745221,274910928015558,274910927491271,274910926442696,560818852565193,560818315169994,560818314645707,30507002302834934255472677865918670,379611858025047785011482832,295012731564574974149791954,27451673835331179581653,295005647204103767823323352,3367337155829698736959615799513,1851340786573205404646491160354512563736794,30506011840789485172599468301488347,311907879299243541086212317,23909610725211147210974,2416152800,4026765538,6174249187,10469216484,36780085478,38390698216,40538181866,44833149164,3490025710,4026896624,7248122098,11543089396,37853958390,38390829304,41612054778,45907022076,129756600832253,116561923903742,116561923379455,129756063437056,129756062912769,402469848453378,398071264547075,398071264022788,402469311058181,402469310533894,391704363136410020340699399,391706724319651455163306248,33650680691583862575370,394124871286943072905269515,33945864629959086248204,191337842970893,200133935993102,186939257491727,472847183614224,481643276636433,468448598135058,226526510551315,235322603573524,222127925072149,235323140444438,235322064605463,508035851194648,516831944216857,503637265715482,101210296604,696978715159895089184689961613275071385886,110874169631,37635807919851809476897,257527913381994995692802339,116241502500,111947714853,110337102118,111947911463,114094936360,24339961233939865276169993920581929,28558900489821163078034899138744618,473913975381508598435877163,2476177510334555939557612818732,494455678061052546466844974,2535534551182010454857556201775,2060145022143449308805405741360,113021456689,82956423474,116241895731,1911609144309572047241520648500,1911606725867492890238977347894,3050424500902124420003460845881,116243075386,301056917940763964056211772,24989077512599129068293972283920701,3733767402735228284338795319614,2416735832577565334771339530560,291385511383846930658562370,36750364204313750999364,20771653705709708026163038458679621,295010370147117758516138311,85080409585223917500413821525277937992,278084965896596592349352266,31288614639056880046412,3268312835528038054057002471758,102286266704,113023684945,102284235090,110874038611,2436495720376259463441191375188,297423793991242605182685525,309521760167592166357209430,28042366043830084112728,229723062631056051436032345,113021522267,2535609505025548435034754519388,478750269027835068952154461,102285480288,696981374102783342633197795423551758405986,3819501137640591716,3773396000105323967912179667301,2535609512110016986025940717929,308304126367774272855937386,113022505323,27747218134252147839341,2535609513438380717716632736110,37783417958417406103920,309521760131528172886528369,2535592580064073812629827588467,309521760167585565797781878,105505984889,20771653705709708188292620749050236,2535609513438380711120369062269,470277161668759962972721534,67797605706495997883648211980384342402,309522645683378482124132739,309522645683378482929439108,84567036294,3119739471842978618173023195527,664302963572076130396118206641637491347848,309522645683343298557350282,102283776395,680645826161727554313344698854611398824333,170161387176959206638004697094633230735,2416744297419774144189433155984,309522645683402684265075089,20771653687573164220604610439745939,83086648552810605844948581005076337045,309521760131563359674536342,24015571433298488652639064568369559,233350725533615477018628505,105505788314,309522645521242299274334621,3763492480381354750471275680158,4169522301286625155102571368864,111948763553,94768894370,28883300220580992939598538756723107,301056475002715806500065701,20771653687573016646671820025696684,20771653702081897369456455469699508,3050424501049752422387882791349,37783526058004213338551,102286004665,3773395998924588214412358717882,37192671763905632932284,2535534550886862543083012657597,111950074302,4129922732009881355041239863743,102284038592,3773381483992414502928971338177,2535534550296548722723844035011,3525801946881099906468214346180,82956292549,3525797111177821447951515521478,301050276302176920407773639,114095002056,295012731672674566863458761,308303240906033340366393803,10385831768338971542009828030419405,1881880445346907620353327534542,101211345360,308304126367774272855413201,309522645665377284733538770,3050428136091370625695795515861,2436495720376259463441191571926,2466273982050450724810612576727,308303240906033336071000536,37634654943360616010202,114094805467,2535609513438380711117683921372,309522645683349892941976029,309521760131528172617109983,3763492480381408740881655828960,302266581756288516842918369,3050406367162458202950262493667,309522645611314291016176100,2535609513438380717717438042597,309522645593277903078920679,555392668548685884668290331002590109766121,3525793483219698919142050632170,36602664210315653419500,24339961175909654795021939850645998,23204007592449161808782309384983024,101212262897,23041728504950476403144989771960819,30830530399284500837764638853992948,28558900509164714133691707377095157,5397395638355251557166957296275062692178432502,4159629665732441675994727584247,301058836456188620449812985,24989077542822864908519858592584186,70456386216624323759461067773664432638,23041728506159402222755218484400639]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 13647266057465753891832430400509217979106241621599918964135318303399274943119051082682808499918282391911771583313900821694234168073358126181252480671291651335991504714296494190613311717167289646834658934404111694192975398910304788549994505152062697550382399240535094387852778236791175258728608326370770235977139659890794891926973282945743966973741982968809599587233084060611809929965349211270050477251065025661214221664797190722129630387437263838913057055319548869687729834769439444915774913002013628432704340491705017638786560777939466264157125083766242255787045307951713896984989990979830388811561576653801097380168608360858136130535128331485832132136847745221570406670195515528852495783238934247238290711345763963806606341901870561995785670517908938597010827419991012561098534409255318779368345652547753640824552078467000475174037674600037615991152260649960454498650483023546219263579907862151835822185728989248182863414913423484762282509113458576173550982925252694926802256113921270537586172959252439366696894505635818194343961706687575396233047082947595722948652536293211345272118188006340979536885368138618230975576551125113481191775229864225537957755110583491841847353153847738207083712299858539999984033211102726423247272938110149639711919739867741435975991405503583777019293540978575966745436827067258490265355115492640868278019669871536205563018001728059189422960268247120976236260751063031129534376551947905306744643194455621691224511509739887016079907483083317353228785602435227246219729726685394591055350992546051867331324407808501283104485211448695871271982467824377696373794620986672322788225393915990325323410251330212648150422903621645952404504919378159445387730519137026985906919528480520596150922089548760719540870613378285601489484202454553113685068102350535577463722997271897054509134292571047440698377982213428282616057251748776899691597615765703284769098973083138428462043929832238074396579865139762725223798569950898677200616158183953262223117259180249309619292124616209565212471069609293779971761272716063955460594881757118199653710833693564909170776218484567328696839710916520701839781709203054572025074777039087573863232897089494500774795970455667147766617846863303688340127301357948929528274172949168546333749624845334993235971336317680722742007282999027620037798924894727438358797911642514947421573527657774979155747038503709406224032757040876453632528880253167049832717302913648703128850863837866470463946603886237732431717637393890845275841224004025452889490027000901308924575560712798098338034835174363719717567940389671233162560295406581373176436601189514181950567089408762970768704506977192057612130166747072421270927776229922966955031717093411917692312947121854133662721443590821467961684971055537299390706905534336658857211808697031084853152324698048654885881153461508117065744243640667330333243719353170126827842786124675546884176119433230762641595914905765907911304756202043670230629909023225894424211435498472870349026307056642517632867128359148504014810811036518911958523105175073290656281505277577890765249872816138788503666587036667983037026752998413861277992917191215237014461091692584152326182837563868238243421927113494221402688783406390189543665210369604896229439383822280967028009164168681066637640654895810823276406163197000403048417442537825805983970426081381855506562802386644395635022012000048500242861605576238589754902597838823577558417330040804554009765981096617871145411972148292381053772903265135774683424454385398438672973086745724873734850050629879222433241322461049576348487100020117096117080392478781128229528251081585447736811637445720529481153570865212599067633246416923876628825747003339243526020214337610209605410370881956405256731197031027795717755117719405984041576297651381508265881540387857189203383070167736517462261286686839943005554944719604060967012669967662438616178506922028683338471128523122510836122116983112853205494568137420802520849259025277280784069958265982534052687036542927949773418884487957548916842728442244854464360229198835307041765983208811959949267186530447650526733199318293692961495828986682802425934356813382155018572852466124887559128784342453747985523679248518348249604331943834250377862157500675578914685544210653386524806071291137615900772166935563984319183086377318055273648744584546059829553393804652975274732221111047206745677985634044038537860123895266344787917193130170407333922865154)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309521760131547963826409984,111946928641,372358007887384040822149635,115170382340,3367340786149004507199608328709,3050356800613450062417428124166,3050356800613450082208637424135,287752387290192786956325385,30830530399284500837729454481379850,116242420235,1938453072505124126963317885601132298506765,309520579431803470082380302,479948568225676996370371088,70452816175774495827795735522111001107,24989077512599129068293976579412500,479958604479581744309408278,70457359891139638563532955323616924186,110873776667,115168023068,24339961175909507221069350174233117,116242682398,3773381483992360453135567295007,3060338910847023991884305273376,1938453072505124126963317885607733932200482,84567101990,2535602251470738844647759024680,22716853402797709424417319644860970,22717170333583424789525594194350635,2416735828444972180940004954668,19797899912666431536179420566295085,114097164847,83086648552810605844948581005076501040,115168154161,3119720129029576518541408604723,2535602259293131190784249074235,2416716485631858346873209000508,27585315141253940271372237661835838,2773151319101256880726643184191,2535573237251068093547833954880,3723878398533908723922275439170,3723878398533908688737902826053,116242879046,1911609144309554043844301951560,309522350535497500080345673,2535602251470738844641315820108,309522055369566930322854477,28558900509164714133691705498047057,102282859090,102283252307,3773352469772257303686535320148,3773352469772257303688145932885,2436495720376259463445486867030,115169989207,3773381488715303467134850044505,19797979134783726370598115173896795,84567298652,696981374102783336583550534367036677165661,28558900509164714133691707108659808,23041728506161468258095874416710245,84566577767,85080734083956028483959120700346536553,77103986340849304360926141043612717676,3367345621852282965716307153517,28883270503974387380156560709915248,2931643918988356115240303334001,3763492480381408725488492253810,2069166696128345225447508863902661367042676,2292419178002394448254877134422637060821624,3109780340941191465814249509497,3763492480381300654490599133818,162184964378319173067663356096038965883,113021063804,3763492480381408776077034001021,301050571450086497807176318,36749337333016075899521,27747218134218052375172,295010370093037178250171013,305885979580639835958940294,114094019207,309522350517430315079471752,113020539529,110873252490,295005647186089369313841803,24015403004543193405159708329284236,109799772813,251480184924657298249781902,2416716485041508486718147039887,24015403004543193405155310282773136,251480184924657299323392657,372366714822651027402134163,309522645737434884140307092,116241765013,30506011840787714231125196656087702,5397335743342004957008384139956039195459457687,34831632655246777520794,3050424501049698372594478256797,696981373615926283982748220930853237166751,111949288096,2466271563903663596975080739489,189424401348636873194902144500269453994,680645824944624516937202231289189549871795,489630011036498777707057845,3723878399124258614864468775608,70456386216624325530816945786311742140,9317956058027188911068416241286539404453251273538647954112,32470161148251430589122,2228553225847625515833628431044,454574999821002989960434374,379620269776376397172642504,33649959941898096775882,3654553756924295329479976161995,696981374102783361978372380764608531010252,2228553227175809090343743525581,116241961678,29938104371886057809117016161915605,3763492480381354750475570647766,114096771799,2436495720376259463439580762840,19959772940113096557003625862894298,23909826915584906826460,29856974733472189105270564448539357,33649779844097590301407,36601258895891119215329,23909718829193849737955,83086161844304760257265753474571834086,34684040540910610682600,33059484033738884518634,212794558696984766614901488,23041728536384761322409794609124081,16772098722737419833344466591986353492928369394,32321614270791040504564,696981373615698460698393135481845781009142,3763492480381300700669818606327,3773395996563116707419159270136,32026394321216353145594,37486702611429177889532,470287197922664710911759102,3763492480381246595901639004927,459410703171527897864082177,295012731564574974148907781,3723878398533872701722326569734,680637185043761743939122031412482794525447,30506011840789780536690616122512136,33060384698677232177930,85080734133505069652937873131429991182,270826834600862953365213969,3773395998924588214418801169170,10385831803405642649062245852812055,1911609144309572045044376441624,244596450049784783571246824308274926363,170161387018506506468455456744780272412,28558900523671824005096054224491293,170161792597375149326935469270069351199,170160656643771133405919196367621657376,170161792765760384473142335308136649505,170160656940913015036217478916998107938,20771653709331762704142295367619363,20771713130453648402395490525582116,20771465502551239279057747935433509,170159358708222711126484595599915029286,170160738011124260766919606919411733287,170161387048231577620373173231452885800,170161792607284714860990719339484091177,1393962083591568819406598220041464106128170,170159845426626029152545229647474791211,1393962082374445952014185685257181921743660,11419337390109899203071994053399248708649816877,20771653687573016412462636016276270,1393962083591568830285897416775412358255407,170161387127454901332125899541952009008,170161387018506509420114718494101017394,3763492480381408751883483222836,3644650234838908650420291539766,188758245818256041771140290495912907576,32174472690159777059641,30108185147923100734266,32174472685761461818171,33945143970446965805884,29517817271173190390589,31583672463447323906878,25385530408289024742207,31436639013189729227584,340930363831959589640278849,423142632912737697581175618,442485446296811935570006851,336094069753274360757031748,336094070185619924984599365,319167042135229309839872838,355439244482743809409618759,423142632912737698654917448,423142632894712303955415881,406213243949297436000260938,324003336069786156507730763,372364058473490014717514572,301051014243997462827766605,297422908529495076428682062,297423793973223807016080208,1267801729533547841065361478481,3763492480381408787059264885586,3723878398533908730530352501587,3109856503562975099229216084820,30911660032861337989466484223644501,35049271596843900279592537636475734,67796956609947007405797159546214552407,696981374102595161235098419262847787504472,10385831787687244639828752843969375,493256788495342665231176544,493257378863210619048629089,4120007117861997082942353642338,4278468278593876283036271448931,4278468280955347790035913347940,4090253029095270880087980479334,4090296556919147956344774660968,4090301392622498481251604566890,4090301396164705704361229620076,4209143638755366494641562391406,115168220015,4248757717651027156438692467569,113023030130,4169481191609535217681524429684,475112864947218479671546742,475123491568991181428036472,106579530617,106580185978,484794307758040261008233340,108725048189,109800559486,109799248767,109798790016,109798921089,20771505121468789985495425749029762,20771505121468789985495423601546115,20771505121468789985495419843449732,20771505121468789985495427896513413,20771505121468789985495417960633222,20771505121468789985495421990933383,20771505121468789985495422527804296,20771505121468789985495430043997065,170160169955072327561178534333081654154,20771703211219954993690113227035533,170160169955072327561232632504192406415,170160169955072327561178582711593997200,170160170014510376031845069783804416913,170161305928483383668219232821807158162,170160169955072327561178565119407690643,170160169955072327561178521138941924244,30255578934535570723733,34682797512225863111574,4863953572553266073,4863988756925354908,2535534550148812603159622914975,2535534550148524341997145625506,2535534550148812572373297337253,32470161148247404024743,276876482852898319552910248,295012731564541987458782121,19797969280834683930549271726265258,170156843293237845337274970937451025326,20771465502551239279057756793803699,170158384855413806339434144583052301237,454588134028921648417870774,2060145022143449308805405610935,2416735833167861145145346495416,2416739461273719756116578145214,37487134913011061199807,20447046011897116604632826269275073,308312981777792936201655234,252573927969500865507000674673435218884,93546542648740630076530833824542979023908257665989,256319725251937743998358471,170160738050738342614347586078379021257,37192960029468036305867,167502525477800362327216208234809529294,11419255706391426855925035618332662243734262736,295011698492852656843920338,460619628919076135833965523,696981374102832883205835612903788915725270,2416735833167915194939288753111,3723878398533872701730917553112,2416739461273719753907621893083,268409573888093161519682525,229723062631075843718976478,3733809719270985422684650345441,170156843293235427485635741679101547493,20771713135289941976664365661623271,11419370057884171926115159326507781668367963112,2436525944407211570107343934441,93547256506735151112503969845569273211207234294763,1393966071843622121142747280882036773753836,170161387018516181416967445886204318702,411048357058066173695497200,26566049920812311679987,67134046473138351511050577483606922229,1557302272904089941304692975750123599893494,2535573237251068093547833758711,2535573237251068093547565323256,2535573237251068093545686012921,3060342538067312729345789694970,2047364697973484414159784232609026472023036,2525679393951152157993381467133,77103986340849304360926145442464535550,2069153403604909313644324564816465576989695]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6277447230226653243702758321013604907961986089983122572936810320939017269571275290006127866510510484162454855062374081720604071577878464392614803087182176094154747155164376642094793986056710521321248071664559457486329191610132662705591777154069155627446140810101130144814002316739392153039617618705257821041258297289626571247986760024635890194774244643509763779654798616486697651978666104956439694865180852775935599236301889937163165878694224340068442978373025011311909983121926838345583466260900876698436641349649441230458329357542161595158749483698889327509493929070572999447948476765291675666202578709469704202658062045551712172161607063755834690404899082099158831451920900507733627995604464877503969993820532179315371222718115980379597229401144254521974117964026236651368054488458698278093875591015332800846541954033219596251195181180901714835543114159775850539246213149635610663519237109271591466837472704415572743759362549704801247316798154692564812119679247372774464707622712122993160557740867213564647791411704160284019759465690944491673039425538814901201340096246077501453539434067913084843065499026600738562193030355819355633856179670974308311458004386620136225759266328876249581620607935439742396409634018976880075537074795019930504401059427503643749323536087541532547813891424409362856288521733737463484512946901822467951861579952373383390808811655369175149900028546902294233286573940602101381803294791192004878832265505592481954795386235343834137271730266261447336824036246739498289855382398245210468260031644569683490631133547011336543851247848289199454332342129301277398777504368813921955469624831187771803568161669004339073125603942944179011017121684375128034127911990479710688148711065478730500166541183470305540536156936896628658092601030896698378374695428970320261896476089663444439236983035812213218092207980362972291110595765794020779716748628900130046565347283352064510017232907555770635668534661534695605504871262755376993400731101711533958572138670413202764713372766825805198483144412350632795659778959341370711201336301439640366552490179292894139745635954056794650437296838090060730272568529907504968876838581482300671142612520424045195596796681979523923554975634878361167475388238460566682801350539449584638265190773511148091392816049049593566823081019511395432010725163004894924159070846341208213270609310420343437204067516016999838925538849829690035806491093567115833522505215634046697361281905149592675041329362988323951527770891663511093456235815154478670796918867433433355113338453791069451581548198319454569961683442363971471731037021073912877984219672447847615508723823055212745221423715487343743259590303675203648495980726529659635636531316717891933497206574714468113466135956108478202789313238784646154756715511094197187180783339598174989009146786332388177493013130151938539902004260192054784684395512525609513012955007363867183911243795780162144718706400956585835946529029626344521261582866663106541090652137702404515521705483744979606997636251641834261630823878046836490766941296195238287059160974545732370528219059226798506858706820988532253903394483073720530033704850511363045834486427974160676649440951745087743761139070539110308355637833771500322737884706489320807122312919386706391489902893078150315997360048144636748129964899998760743998265087322758086949313402919681685629933127133645029982047107562923719348071579275678556411372843750549332491747437130864386410580345831848961614533980104726603981698698039985493039369464406325831806109192953524259549918021015420200344633102543313424593815524438139878112259337198882408178170680563869709549147863533502575653537239860027185910082266903123058879045332152043619444277158010816658929318601419808172544330655070752194994465628254852590875874397481126658972649685027022956903307763744662359772672124866413834540933432731849534186549297671590167606633281982129848694607449531143870657337098833177434133659500825573615519376602112012594393769586414996592766443664225162919692410574613636015476554518140978664225518833223937338869873326998518390160936948050467012162262098574545697654982526)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [205712578118789324550775387671112976959615815510921522962369942547,279811905220486822755186768686405522453,28883389355890008650011861386040344,102285612057,83086161804701564202666733377900811294,45611862835283537492595670952924209223801458210080817251435070527239296055,3723878398533656513547049145400,277153449228916991009379161167478527034,291384330143556117121471552,1248192555935000891037739943686800927867485701320021069,24339961177118137820708011818652751,93547077970087850516972568518566043627701888029779,71783180135054858235495241966531974231,3842681951956134581177951196248,3763492480381300674281539540059,29856974723800044570495395517994076,10385831797359241744817104956593246,2535592586705640271699150017631,4159633292952730481638818845793,2535534550296548722721964987490,279289906678997778231399525,279289906678997778227237990,299846662153940440689710183,170159358708226337903943439487439148136,392916535835196397548016745,20771099034819958667077348381824111,36601637270827585770609,163513705180270131314024230653755331698,5174273840196140618334971227265175119138002036,82955900021,3060299007143878265346250642550,277153449228916991009307096971806905466,36306615475246240863356,82955768957,33649959783549092664447,299847992103104139846980736,2535573237251068082550569997441,2535534551181992440460926030978,2436499348039162022868653216899,309522645737421678457885828,95841588357,3060328028448395935792596391046,2535534551182082530049686672519,2535534550886862565077272663176,2357271184491735884367112213641,19148892559436573398894741836928140,3050424501049698372588841571470,22717170333585195676965467746669711,357857391305911442713318545,3119722547176345631982457656477,4040787420632753455921579234463,1125473186273193690495435806302118689965776031868654755,2069121502376488532258625379062502541661354,1393949454383997176396786977177524926092460,295011108088942715088802991,170159358708222708027251392254155101360,45677323562231731524274072920384882694458347558065,22717170368644487545956448611275954,2535609509748491449034037269683,309522645467177120492655796,37045314008291889779894,295012731672674566862410935,29856974723800044570495395249558712,32911838036754411623609,2337507670653596706381431477437,276877220776704463463421121,75529227005228871135702049142757231277619619600500240580482243,93546988805215359798898928208736584321759251993798,309522645467177112707241160,309522645467177110828192969,1350402617231220314772453588674158735267019,276876482852898336196400332,37487080986365644444878,1393960753714506188805126134953239604303056,27452052210267646137562,24096770406033785638477357816878303,256315592694814884812985570,93546632004192519030004259496176136852977703916772,2535599834652171315704401695974,34831632655242214118632,297428959638095568348845292,1393966071518984719194296565855093734184173,85080409585228759254296400410623382771,696981374102832883206426034821534257517818,696981374102832883207163850541287111136508,3109856503562993133419739550977,10225193418219527299371861103900852836386578946086748230933,1393954107006510856600500542532774679876891,168822178809387606603971444087015478557,696981373615926269470915442552304879703329,45676966728519847455252540986664868638207768663331,3763492480381156550297638573348,10385811996363685016678019982038310,14118221077468883868728607644390696,696981374102783355926363648201103472465193,85080734113695610434880810926968804651,85080734133492979066594167933251491121,93546364357113917198318654529987183904555297346868,2416720116099134423836301366581,736385646435851453441022134830014390995975022057887036,3060342538067312797528396535101,85080734113695610434880810926969328959,259947093583189105867265345,2476177510334664067738701993282,276876482852898333780481347,2535592586705766442870347633988,309518217906306064357266758,11419364598742521389687225967045858620283491657,2535534551182082510254449923402,123626479682905264308842688850356737356,3060338901991577922423774582094,3050424501049752422387882267983,373590104114741493712557394,696981373615817302942164531988236096935252,1393966070788699087697292824158369447089498,34387865828215995045211,2228552018249989541686609057118,309518217960358043091506527,20690514167402745472228194331530592,1238086335986491268133580739937,34481304692310739782954165007095139,24339961175909212001093382643946852,301058541308287839143499110,28883300220580402643788181124978023,34093618750726335108457,170156843293245098892192658712499459434,31287101203049666483563,2535602259293131190786664994157,309522645232919560387007855,3892234614885201898028365321585,2535573237251068093545686472050,85080734143402544010713867017989526903,3050424501049698372593137063289,24988522910625383073479552463050106,170159358708222710683762737830885791099,3050424501049698372587767829884,24989077562165678022353925388408193,85080734083981415483268999769270228355,2535534551182010448260486436228,309521760167550372834743686,20771713119576857800725985287411081,3423140386208716171,4467966688095802765,10142403264407387126731452154418574,1238086335987229873867779773839,164842770877160502116455030367368549778,270824768565526694137337235,270822702530190434909459860,309521759915285021760066966,32617194547928806299031,188758245887610907264672341348112569754,3763488853161210035830299432348,85080571794990405781694210867874370977,10323273131373531958878941419881065943535282471914682127784,170159845505859027370088025757717566889,73112570400034631188710815706995168683,11419288380809973328594639043705538869555303855,170161387127464575837915969341695661489,309521759573011450078991794,309521759789204022328333748,261155133526676654541411766,222466703393909317098968504,233349840089919731243095481,24340010752750362402902629859857851,23203690676168195185877944975693245,1393966071437894677935985541745289998570947,2535609505025620494827547694532,2069085617926151090233349472866192312931783,170161874004295204672834538475558475208,170161387176977338606819507481964647885,67798741600669224645452894423341995471,3525804365175551058874964514258,2227012519653604516969650643044061765899731,93547479203727314449488581177599095229110697792985,2822654423304230979103673423322,36602447773617727247836,2357317124706043034587751716317,275661652219459536560625118,295009779797257610433041888,24989127097901136677734560738088417,577178715886279451109385750502753301632483,3773352469772257303688146195940,83086161844304760256977487909752542696,309522645683402684265076201,37634781048553328580074,631635859755516942799583184777927449515501,443686401555536114834609647,3050435381382074904257051629040,81345353201,308309291618259886177228277,696981374102783336583550101968689448752630,36749391391605303514615,32617194543530491057656,170161792607284714270316584614330570233,170156843293223337194421931659279406587,2535609513438380704522493203964,2416735833167915194939288622589,2535609513438380717724418381310,3050387024349290319090063021567]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4145390462743371384261483740552803499515896811028517676915902279402264652809735162744923585405085161093986127370781153432532438115622570201229786975721269315955364054519157087629926468864058632660653303887791696119270926371954720653786039188497925625585762532054772816611641770147441957263783568437821389621492034871534468264207876087830852603269024266991444463498001887613562934502661214270085718531235397258417570283796979780473890309961355360493448596287432674826547182432426237534088931770049079536790458048351512844008824597501110796884747290790753198169469635830827398382371428442083699336315190839743771266776909063391967027024270370594978435861004344404670904012006032537106717810061127366768703004951115028990217820476349973500440711560980860905916575746434504558460867702910979732890567693142108118791306577913315460499003013885298647704582678166686744532893313691035391931199103331440339189528239865637387453934276695087737303777377174295618699923617559453790948296678448838377054402517528179681111493113867762559598556982111404154814118836826420912725025568497141918400897228866291166949061611312392813399737857519423372481324739033277804788378354331505426156820527164482502726985795226600578735600215392207727682911092302324045148536218883532403602727779609282214962434590223544924431701140185243205035193662054912962603702354633838624660604577571998361599929001994390886549734664713819251516451709674704233031127149008263497126418541106004362439729183431674721735676102129146287306433310599359214262546379923167798444629646492922287019131393110710126764071332402617149445256885555491723416125836026650105172572713317931738320500841389984222549224492303246481698903691897868486771241337088679135008063399434323033905579454087990398684006500230716027328783018064616782054805203717431481487593688617791150664053869135344525290559123606139741582113666088007246227741403641334382680569359917819968735374903752675077938091923653726884424592392830677065071176024605590613994028835375622426437842691796915275053622559639752063881228461938679357897091558721701377825129002184188942893502092267341354487749912133657027126725478278908830007732561910066838314894804087500170103539941213456958714932361062342465311885426024839837172975533021814924043523044466619696273124880274520700726015538333162363868785770435842760511728588059804169261470696701164988083977227612701264035661454250804048833036388342493466298784330157350105544762251809383759836964504385472346170433528847678705313449977981360490549568623126677343073265162096478064193797873275525066538340855683025477335541539345396902418799939826079883256630927522142770203458294298847559434072423725935034502300824618492009974032572248093944230115027778070251502197040317215868917631558874892512654462576828157925372874238838838464156384568794564631118760851327380475473240583717789619467751531172841315940425118202476074858996810760515634013532033393497192251489691894934162072412693484980604190957705107139400710957548845026263871989832486134294609540369808129510607866188661697723151603731996590638082094466257317294344749407616733145504368160796502826189628853329954067690320874719247235375720125777762895348987445551672162083681361689846874341303986552007254318170757215767497267938714304849598946174031260413429121887043842815210631620247973359618711349472160408918916984337360160401018930674545290828113529321374592046576748919710981838970705831398342237838634144158081996488146063447645075630775204872513808651843920077534606244886027834495397126303509294614839538362293259228257939320743095299804091859425391104938170591232019846)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3050387024349290319090063152641,36306507388855183971843,23041778062448813709110373809427972,23041728506159402168703226862933510,479958309151519384916858376,238184952586128548187149833,2003805897119490486601946643012169627080204,31288416254140858668557,362686601186334227162306063,35049241881443712377145271124760080,1272149491666300458289085926913464087531104615779210773,170161387176995477069626962895728023065,30830500685096632955841576960923162,36159653829664943248924,295005647204103770776639005,1393941476419537256280263385992736911857183,696981373615926269470767868599715203159586,1393962083591568815778787581399862261782053,309521760131528181208061478,257528356446190115056555559,33797732162838648165932,3723878398533872664338930374190,67797524626382444011397843746247808560,3367337155682124784364033807922,459410703171492704633394740,170161792736037732501209631342425216566,3723878398533818623342425708087,10142403270453787094221273487939128,696981374021653723560518189300762537137722,34978125583382422361659,27585225986602111447124855753578045,4169522301286625155102569797182,307088411101201899805120063,2416692306082340262380816700992,33832128924828120125821589575046721,33832327020619486815331351280916036,2535602259293131190783443768901,256314707251099346485909062,33060384707474399073864,30831481242412103922122629107848777,252571494337839955330118649648293779018,93547211888905882959132346790127552037499592185419,1260165177169609706096111527340017896493736958324053581,2535602256193681858646504379982,93546542763094782251336434945779098389302283802192,233350873107537271506867795,23413285109347783402210234225693760322868257176169647926749455865885759086,2047364698541441415172483304642159219185264,20771713119577005320567209178240627,2535573237250959996159244408437,231612340201668250539155895055999761841737998346558237206612270716694647543495,4090301392622498481252409874120,2535573237251068084749592991444,83086161844304760256959469112122808021,3208861485036234814373688153815,10385831803404314033131170755811044,19473341744925124201599600853817176,421298986952403397058476026320507763030637377862455482898908616543,411053226980487224038823804,3763488852275532122114085492615,2060165573882382757501375747983,3451281297297439125104967660388883799088749873382561093108384003823615]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 7534483563561087022184301787159323011109629871511520179058207515442134517929886884153218594427298573925937943027074026267709221981206782828073467962356477766412167364417865296041570173002822131330246613863215989269454086493370245310419365352885214769148943806862895786399356974802120834379950972652733787167116743489969606463871901421809529493764316464205549901894094853221959115346272833239993607489390462183661613901561284147873838648257803927816618448419764662300091700238756261425517268989712734845394951856648972108047743849482502505399044308170720675519163493053805957984616218626497772959244015679905380638763347184200403448377138178442089292486542083195317445220604263126000663028656497780747866709857475980595334162316507769274726324153841486867220743028573576051394844113155679315140547539660685855410839872844298360070349658297991358148666108340858069403775664050182274873525430187008217054151589142809909224985441334114983338396879054539073310915869360449810810731001697325372213374816969195933852549789035178012218387279565084960423353336637170791298366049471753024463641561632017052846398430066466755636265059526792131732910971291398503453067631036273470933006661290833741886027893015563453123946934852959716634410492265267901830175849604627231972681820028785545408771681864176843757937224230617343659971640121305209081337159425063171784676662902242085666534392410300385974320970998125132238239246736655575541464569077493074626236353968764588345434535246170365148610020250319511993089380451656385040690105332480575085031935608075670842102975801442100677029003896366324057070616345048127090812443906084682918538364841932651214190337297938842181801871754723270610580184609628687376590372242078512437576184551319942541558291447206541591824401222006529363871723058899540283939012402475862165917553207137028140119549749957256766787916964960361836687191289113699466435927791251876173967586990560584038117495249756337599446049873820605800984549102847374575648491265288843989840766496207104605299029608177045653703883821723923381878555227183401630442678533167823639089858939773537880248336158696228831494783876173416561051684738110289457676010644366781005694697709833628535489497689012249191527893630358465769581146835164237579080303068911752709636427120153693082668207921646745427035372186533204336371904381159126851117287774542154006366190054649584023438819835159522934756206280760909267044839419389749879078457308256165832643029173028270836411382259009657813292907465740325335756966986885378661583633805126042996603545240548957715654266743678730072023248157615043554745795622268602355899123622866580132247708642699893929314124256196990224065916662856516548979463948626030853757388903939628834593400497341393629825261177072308869409547880420918119201247367288129518233522095843755743887461831988113876565893544539172725850768329142905857554389639965152351175945121312687384680367571351689835032793184877610250665106407646688002818049227622337621886881296721892396184488836666972352373177408170232010)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [34156845574283226654767691946825979,85080734133492976262689068722957359358,196735561181581219042491285537764317488,3723878398533818590357076351295,2535534551182010454859166816659,37634835091749663349143,2060165573882382757501375617432,251485055405562098671294873,11419370053230332051839553295090885159869684129,51428098993213305304989749306702607791825851789850518519454126,3644784435049943125576337594800,8386082106241005575766353622873513864410601915,5575845161403293275908102450942037030537992652,33797822254624552360398,276871759909884328860096975,299847400960540079474612689,22717170333583424771511195684870611,33507352825232333363208535753202132,3882326258719940343936451811798,37192960029470452226520,83084944741267384262372136243547478494,2297888753102746234897924626911,39881383658228796870685496806610442721,272040779520379029367167459,3060255481682175350000681490916,3000880303404967150985767492069,163513705180270131314024230651876186599,11419293806716704555684149613175411348932270572,170160088944291875860781538459695127021,680645826161727554313344410589044968659438,2535534550148902617972999854575,20771495232457503999212441372137969,170156843293246307818138411514636933620,37783417916627104864757,37783417958408547637750,37635411574486292732407,31436639006588096059898,309522645467177113512548859,170156843293223335866166286359644281340,459410703171512495842433533,276876482798848542256011774,170161224818665306250625718101280233983]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 651322646997142334260941122356067079387271951909895719771452342212415134152031687363576799661248740178149085510566017013402202825228201293308677985402108892207769257074017016644737938922444963902947157636992071985095011713241876658797923058860762561886154001897350176635231410002203421522666280612751605908087095749773895372177716533371721421388262568008307393696410914917267860817401807605941836529549855811257958670461799993934068867710599176599053111213791061055829155370400037578914357632555784534891191786264728770185702023271367783610689842052473709182108675258534330637285683375928847942586811051442206304628618505836952874165602711750553281338690433203517741630553247304092522101412572543549565616777588900241474568695361067077502944623863173416199849629209608250363339886798399605941902867066007160096218329483568472447307378273962737000360513578958617648587593995941236865777762949435035889052313689825810507806320729625604400336023292269296080491475428851775794687531783681484625648046814647002999858097466885907554614731503155476190811408105977049460792954586706122282614099681943948326347510665932730407929219738896612406451027305483086690146472244251720867492076031416989356275780317183854612399913724816351933281709783659609825741740131783613434885239134644630607327831331332145122635251684106121866376730097327904652612293000047251314146286062794164739590983964691751074653202162388390029403261727686093493937602641215427346950934801339131551654306343176299498095617243067936848837003441957914833323216655941258928014930118514681307950465079694056776729637565760499156123216062918201401898666206841125397793741873072400661787675593846584723456330055008601223906724027783998437613656759986890630007188527365995825120051712542932332120675904138502248303070220623986502808607336992401886425169092356586834370678326097191373237766604117902801164744879310123288288095156784935740080880351634948626342953130811654561589586203695927663240406236975894953619220170568788554325345608152104136079857947113738971771630984650515071279572142003170773588215287271912299751040197253157010490597127961469941657055380960228551953899940037692493348557495215063157297665063258886239045241115959710025235073203786332443511344997441127362627515091101406628361488524991285469377376657541974733919923923543674045860207826922234325562332695887818833614689484332127414980285211762821065301519475483886370234487380111928701856256188049698971766499277238286128170174706681026759027681844174257388415407373427913626224369188675577586824683890262293171351127333319437996610566284799985095388378842012878779840675425945944744165648089758832176158369223335988777257280003087410410757758263318096474942661684033932310750599645637363175510969866785033181048521380077106918702230653324348400399201156448186512883263960633044703357682841382440201129681974916186696312553299329054434457105353670135444240807619054932995405853689424530655284356)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [151133585935835589569190400,272040041290279719398939137,276872497851709278186281475,459410703171527889005484550,170161387038308711393761162995674585607,251485055405562098671163917,3525789856442185959491767671310,1238086335987392001253194373648,1267801730861713414372449491473,3525804362961725590651708676626,3525793483957514632296224037395,2525696320241621097392370752020,170161873895369779399736870398590917141,3050430545678742395942117087766,3367348035571725408464978876951,4129922732009214690340228733464,11419337383464976495576073411224451122450078233,4090256657200985369275139725851,8600633083084024112648552952437276,23041778053986333224013949181925917,10142234890053606314054211425573406,10385792185696870026159227760056863,23041778062452503310179474363816481,170161873875573619103565351852227631650,20608176124192823071773857920719395,10385831800987052239343518724790820,15091123008167146522075523541244453,1393966070950968268045935008827025978759718,10142205168611741242949953351457319,19960169089388443691848181800868392,83086648750910034172654521025814075945,85080734083947566003203784101304637994,85080734143412215417198796830121138731,85080734083962073113039159651401112108,70456386216586847059251190246918003245,249922448552422045979533735536020298286,2047375332365407684828060050250197219023407,1023691663359497750948041213714282748484145,1393956763190456577578779753760967287249458,5575801602602520441315007444661238847437478451,1248192555934793988723529972610682611881254232887859764,5567854350010197447826619989370631008764826441660256012127069379172917,2416744297419774144188359547452,766336932560020284134721251508420774694426520909191744,295005647204103774530083393,2337514925536680037839022496331,2228535088418015971499210840653,276876482852902735050086991,372373504827760416759913041,28485195987986680093266,2535602251470612715264715299411,24340129601038615233457584094714453,3773395998924552176819246733910,170159764396024027647711448563101669975,2139382856949714265776266058329,307100807313395377035975258,249913362864823781420832196868781152859,309521759915322405422930525,430393531643407235837729375,11419266603402536300665361388595072430776457825,372367009952535204732901987,309521760131528175302449765,2416740668871193653455987448422,11419337388781158212933593374072436821371853418,1065605694123323202886403400936096342299163153603369582,93546988805216024656424385194893043872658515499633,1822466577016127052733388954227,20771495216737926389180940400138868,1393938153349547816964009000255724551805558,308304569071606643158719095,1238086333625308026694462642818,30588389394091790920562570439727749,2535609513438380704520614156934,730416145005474574574114663943723623212258854901979786,285340734711847580704873099,308309291618191715114621582,299849025319003227543575183,24421288964529243791253746905586327,3763488852275622205095306238616,30911541116865416832086569659439769,23041778062448813961316353404705434,3050356800170584100455439964827,3763488851832612035582506211997,24340129601038762897482166049315486,61151628056158386069895997406646704799,309522645611292308568742560,696981374102545613409348063619647491840674,3763492480381246611295070231203,3763488851832612105955277445796,2436525943521749829174854392485,276871169560024181851691686,11419337383465138784563463567436969298039347879,631635859755516942799583328910709858900648,2525631029834655677144770386602,2258198499187486286597552511659,307100807313368986607196844,275666375792860923899845294,275666374730075200696228527,33832128924828120053757395245603504,308312981777786339131890353,291385954105731089848113844,2535592584787088904016773520053,1393962083591568830289144205861971824679607,3050424501049698372592063322809,299847992103141523242326714,275666523384999464892766908,2535602259293131206179828701885,257529684737870812538510014,276871759909884336914471618,301050276284162521898818243,11419370059878419647169246911326380557990828747,85080734143383198392956350007671036620,279811905220486822755186775288039217870,82955967189,151133585647605209121987286,83086161844296297776240185505529600729,1393962082699113087495826153259482438638362,1023691663359497749737934586297354733591359,30830500685095895032000235791358883,379630895064931853268753316,2535609505025620492630135151526,766318296273038641854846561162315454046609991121869786,309521760167611957567560668,3723878398533368230394339826653,3763488853161210035821708483550,6277679483068732554071576551597494460551320790295762017275,4209054166732307195291261737980,93546988799757547863235164179922030850803706993663]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 874103079003107365948954450602810940181056902232737294971261145426755090141525082790026923950073725116229760281202184496552943948192389197577421070548868587761961662262733240782140682580962553009074823896526705646207699540999045012752396451828266912636518033238432656374928932955347492587665373374553884721842824360215175379809391677588146673685623787239988407661502522295950562622289773356220826438514752116119550824034450977458881759610825734993559163508402652011367381415759045763959043549621767049264230130548871120510782624235665120562788267051749534224315795846523558663396739628169508805113894578731722378999090735878819878939048174724582289558241619683007980580463111119341787929306419040532861360636394636286021220374892029467860104098044046095178782650944954051476762702294294028253127292174451972088718008257690662928495025621542482263558246321629157460774997463889008891489400665089830686157328092960715662117782708797377556955246365038093954215392682496170235445258999736032533764457506350982780758344683403926725157008404267783567207198338250152918971754631672883469961577547780546194773981938829091072600343226972188456643719045743734738188773142711559940325261756981864487226690146392104152891900077944598815158076581414495672068257009069896500464561898105440377507096733890257598770305562698772882726995594202527069676583749757943791735049830945046286692523080158715930602859560351955103574176695315572205192101077100617532258665746378405587627327684953182458182728871239181040190994865941709592552943093222879753038255119854377111372240328327945817064433814145952799096394581942689336475984902079333275964390830976563607798034982718815416753052097969151706532568358836977852570882461884437473761252756572168570651136928089896817883865921082515562307558438331443729110369753397975558727607354686112422121105105714292316263626263779970248572107841519233527254657412052881790598709173587204442992811715381952851965520985809513808261215022999512078245508673371035837837585462460986037785292075670357995499836092644082588560127517740063732266869580854793157924593018887991787325494477865984836717534930425414928010186966789299674444021529212581360779581339203703518494654265254640460486118996799945857284012943187362746010064379323371585426992158927310916656101049561015178490396722816009138364626503385328616985380112778909477182578458821502668121402193881678113583973607874093822682928237218984129961368334481699417824607477483989677137295879902435852108102889671969175546798746571257428970262272451631049588114486128715129561280001536409991518924646585887914564199265489595716302748445137893639925765693028880962231748950278821481277289140593362350100471761863663817650160530771050091688096425459620985337304333912182547717674777147672332519154796205253077367046808250701435827878961651551782458042569045165821322003920310227591009376245754382021374475540682899757102971310924699440920009402210928983433191836904463242600728946493251230879735685128785490081930327472942390114882621785521905528981263824480500694895867694567955194381055174600804495835640307969337387944426848911485917948943473963489881146629255533336837042750446850342392032874514325250917288601674435108553688693559141120095833628356515195095853100005092893466687273732457095016643455466512418056474781847572407435685039119229621948812287392058330363488130438)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [459410260377623521054333957,1393962082698994216234440722962855403396228,93544713900517412335747130984030581389923082149028,7061745375082159269,11419337390112333448800731002851866957381049514,2614665985904472213940546444463,309521759915375181712628913,494463352555136346871110834,224886916450593578097122484,307093872184388361979370678,256319723558434733344595128,301050571432061099081243833,15543040978629454777842634577275592962439338074367364379211187467709361899582968175805,3050406367162458202950262365375,3723878398533872686337485446337,1916655063575693999298098441904903649041603,231605493601892367430766941187520308559579478835783647755638869819729104739524,3050387024349236269293706845385,285341177433676756256201930,2773169452988929417928004312270,231605493601892367430766941187520308559608725178352756428153403855710917434577,1812555803146926324958976580818,3050356800613450073412544404691,1531978380670169577188985034110388176843346943760110785122184253979572672509154769129166740693,231607591800184950042119254491874202405784752832004933996785805088902176971992,3723878398533530359980925164761,23204007592449162097017086804532442,3109849250008075445639591140571,3525783811222792113366019251420,379630897064532291407912157,30505942506474107692912768907484382,233349692191672781339008225,1339503611224640976504080513083081382501603,2436499347153718307328715693284,146896732600570261931059134124626910437,170161549307493896624794143892810177768,2822606057120726298712267988201,2436495720228649482054496197866,284124281611710407660215532,231605493601892367430766941187520308537827994671454192597182356965904317816045,3090490883059096515831693214859037081713801658974217340692333846286826800593935599,646734717777559273623985843100149435132817894922495473564206111984,640152699548274449455365966369920033112886951459961154110811675889,671417286137377364256310380838509692707637521350298300512379772146,651671231449522891750450750647821486647844690962695342152196463859,646734717777559273623985843100149435132896483365794602562150636788,673062790694698570298465350021067043212541668772632751377783856373,653316736006844097792605719830378837152748838385029793017600548086,207399332364452812043822946845697898687688402454998908437874102296942588031963546276535543,81960117936691572785194138285950890223100726089814095145377018,209388625310091958612444475838285182048093151622765602079093435504663597286361162418691324,3031252380862871004202383954908634456675208553679747076060897048040317561352690941,28272154980699751883638542625429725167961947273485886331135754214817602814,78947109103705966018552959362811210343371152808656785078394111,231605493601892367430766941187520308559608724610425438171841271624454816013568,231605493601892367430766941187520308559616700952054888581955911658041979903233,231605493601892367430766941187520308537827330463163950811898527612328315329794,231605493601892367430766941187520308575950254564259934827607110615648392387843,1450496941616790133738247206570721840198686957504460224455763760449702379897299276573779827972,28272154980699751883638542625429768726762720108078979861370772931473513734,295009779797226828402892040,15659902110183866727165924483833097,295006385145924310243319050,11419255687114780963694564724673861083579555083,299840317266700586930937101,24015492194255641885658020816919822,305886717522460378378935567,3367337155829698736953710189841,231605493601892367430766941187520308537827994671147175004220903534783497444627,3050387024349344368883466542356,217629080518937895750245654,631625222361400860412625312357990850501911,5174273821584839267129660755574919706605919512,2466273990020326920764349259034,664292329748109851069134687919590429302044,411052931922660649335397664,664292329748109851069134687923989281119521,2416724952245188803124070227234,653316736006844097792605719830378837152763346527972932881261731110,270826392851934456319057191,27156904261108635737385,169105443160899240597858513737990934942021480311860834346419887883869403920524118954548524,299847252377682208361979181,309522645611279106643565870,28272154980699751883638543356225210666001907197471258238345559897394060622,36602375751213432479055,93547479519631654614088041470334988557776313261396,10385831793732464285973217432345945,421300393807958560528579206542966526013778771303230716327672683876,12549966894450029176332165399432299944700698163282827774777394032545736230257201673337222847470951,231605493601892367430766941187520665409648178493357716148135357153539594067322,93547479519628995833478869473522369175226640473469,11419266600079060554060183743467652182035078526,369129250512924653082910299139055975136259265241466031019408517720766092844417,75109576449606548619117637523169549698,308310915688428876219194755,85080734133488140559410610212701117837,11062411053626450785311927541884719139659226518,10385831803401509659648809564413338,3763492480381300654490329718171,1916611200999409928014089363216950677478815,170159845505859030321747287507038313888,83313979409967709533715750783880761845693100596641,2456330566888990515666221800869,5709671416650001301324408101162603046240820648,10385831759876343176705040727317931,1393966071681174666545606687548940646030765,631603954388920033909855359428586725711278,83085918386064874237383499096763178419,11419337383464976376708440721534172080054934965,10142324030199653918863712181591485,2535573241531253187980686826942,37634835038960754892223,29856974723800044570495393638948288,1065608983126449843043044246157962888101693704470961605,83086648671658897935008112876353789386,309521760167576760308506059,2535573241531253212182023937484,85080734054256347578266549797810118097,2535609513438434760912161185234,81960117936691572785194138285950890235190574924044317278248403,29856945013239101721368796059966932,2535534551182010448262097051094,615299647443525319996192575471843457670617,170161873984536521077179195011459128798,90624074787994814455689503248164587532471642136035,297428959638095574791593444,83086567542025315194610103456054943209,3763488853161210035821440048618,11419370059213399812917829084626413585031962095,6253324192574635868991006890240468764779193205897504234995,1897343866038269775269468879176546228713908413577039172532366612953555690406419960,1241451105997666432722067779858752833592825,28272990837785143662721095457505569493934799911363927050499577195944222206,24015492194255641885662416715652607]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1052164666305253882999647989451463910215324892614012193514206871674422643928080966125043764142732939267061541023740899610208967786916723240533425394566223584318687838075635120323073688498081372806694913538930586288844350271652266721092208372826976965422016816626686766908996983604701103374867886470615113389842062710914855963635823953512567195389226217725738769653440054684526174025793193789949162166470629063896929216249904790730617590929417224814585570274766697259673030852242355809732662301306219304382927831172970757336928766537077495786873117445741514905752739132963888755476812634300353692064556257609453870248176599702255111309276332341682999413114782848237895049512552610561460031037032617036652547909230958003162146735252091089725867205463277642884916538290833601227804069334229379760091818951141304311542726397859324050084680768951763382993570997684459249268709177953960363214112508280660191159169383735669193108220896546815027128774502283109978198391756791826702505633288903890666661317903390770580588677736918014425890511361879651289269309557463983784958364591622167111991144567557196842958671698148542178558148724910651236983652381280382096747451584589665645035787039723792792061834474417206335187209829396342278670387484555485741502506149490503624294604077775565999394960564624612227585875176067331140090223265349745790836275583024508286112409537047436200794042243875410104564432333228873021959717697781712788689741544861210992582062238938867633917991805926837841908254778149949593812288738571634130679253046933905151361216265766411376698649479563790011576795760152241524404769689634789543811953093444514322043504610852812384977780595837198821011363284588333435755368332885646153591634593092505666086449240655353828329033626681576240217366100052367464354131151798593686802218013464895119705294047395015999016220804817714725230717138368002578498267914432930359794616734856952413219081342311359557872165167667612718826247852524162232011283924265210598297822207566986971204009788929906207930071951364894693929076046060074338719867576607224839560798845605583313471560278362323973503281202551967776456485930383061512727682586936531533177505541223715059805259305479364610457131894626282684006298011759239458967397402408766390411663945369819542341827007991394008312860050433995889422224039714816113240154021289076568283036633043776087381702272390134448915051382017834299229509940594668552842117958105079548988793269991485175760610068662769195353021912250035703090537644791009244488487246659251806201694342645842280042268118241616769997884178451275020493066212789581202168395037369163048613347102396145059211445624795142887554573307499358025201645648056773770007969785659070345857711092893933764284418395450242762913848288906853852667036506050696421842638418011285950075195320246537688923739410921947525051459733113218151119926252200996119543663941868879586106476453866928258798204931350307480254840637985833826878230955540401866349564522200563806361366504865295762271521784453084291309290014830329769085525241051609312004539303038513137694475603919109942736183043445992032126151757008253357935185944186398880981064062013549173675232277939815021780344434720836320919788347980901108632327467835831396493567919956413553411153470363805615790119844521242914163303255648996928961597856219488372360196555137732973947823033131937404409324417288815927889609)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [89527145450019997063893385914856695398487108099660,1393966070950968268045935008851215234571893,37635645818847963881119,680645825918229661659851106907545137880738,127326466636040315113876426535799732642710626798941649998997700229555152731102569723797172,73925427900986868637834923496443363528582004792965009168277214,20771713065169145133757124698578656,766340951867732886446240084759914888333861723864440549,1838043842337636181925849172654952310749936032292085582651007723001468155637407474,46773628212513748399704158986458145880950144900957,2525622567353521822651808227209,455783187248401928799526795,28272990824622714142210681754897021770300892147999965869975179349671714725,231612340916189121486570362616702816772101807644327117310965383720400441647025,6253318210284486324311511597115835142911194516636201230261,11419370057218016039194300766138283957510840250,20771713132870466933884635303583684,28272990837787554069787489059825053362174731728209676212690050985602326498,1897368297006169267283016863469133823020605998150627178783124920622862242901958641,421300393906068208160234524279496570743330717035118210471682514942,102809328925633356282872336653048044503128581571870871421222425155560689863073670709219459205463711743]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2109366335729609334562836646384173353800910080438275091436874153004966488524344260389456219527258086759458869982969152373747469552572094727133693989300025307292760757798263680390602556354356941707130616593263688370456543621440621870957754146157876499211880793977504051099702965073457298372828754580647246426584373176848883995973892349311697006755664465598793141945874618607776583871897923666351981846421191534390306435944211569283545014050950957118714457363975104585968174010266895319386027372863276508038893493198506396884025215084000907386560353794090148294246938791230015506472745876281493380906390784436191180581547000762571194172198509327434683777869590858097761766857676801960356345901000765025251589172748342431560973724726583766305875634503766343125320205917218076235588843541945451148025581664997847342901941881210902370295594737431308697922778463636145757168497130203235560814620128572531650669947810876686357090970503757442934751337293320423237457056782784036389207538009189403613885919372404970753322328649828821339897029535549527948685615624552770876688694809358031862339948915773882085489150073410537874951545392021686349978753825518576491362525143317677835915223084335425928460946809108351944000477831863058413682874908122365812844812745098158673845140709036618507067283892852692003911164267977643128840421785074127659968739917327918362257266494407450069513352841138347211411799059281610030670064702482721692384595149325523022515974113057617825122304326326752458988988538161039419498950157753069127266774129779868965165571496266007080506745187170187406439473551659545657168306619212206485486707157095551123863447104013538412129920620398092687488385372080954114125864498184728360481450422837007779515685484579654142507921067730482641365634587746543901431725482417426310909762994214376972086464150405140488394121948632272681059513981148973296048507257670983399878411912347343138946771875376724184447488116835716368139759612713594351285426391295540452631540820521005654613173198117119570389161004418898119682809002928621737877326015993819228611805895191487417558428379669838283516761414377017871126190388014115911861921469071530763387410228825080512743450409407014450942173247899739004074842365338393125000070774735081300194290363721679291667134311165462358851135472456315329817144713493283874842512445178883628959168115273040220761980868258212092178799985633027433903072739603238889161342673184003504192213615026420349177111974809831743227684678933786929228010793356735170670686328131170625253998704064465680458411705370171851036585860601879674188503444406987682606540204048369902902708330946669403158191286973510785895184998343484395326773961420724239947710302951746023152489722760217923505130687606629348676099786627062959653184323091660498504317192528988610136248087773200490704947669040199860096366472867536206457549107576649353208006717)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3763492480381408787072150282450,15542781571782265028549368473608365801112137060432969466938195469575904421489489944839,270825949157147413696127248,36601078556171745665298,36601583168238294180117,93544713911404452531421889470036623945178896343325,475120244689819433395429662,1604554069186609504696944337252,170161873984513551486498430672793706913,170161873984474864532087159440443122116,170161873895381868657951050880056762821,270825949643542771864478154,3451292825271327409937827362658327852819883602306803209682316994453977,2535573237251068093547833958874,296214868171627981108355547,278086737036158882882494940,1339504276001264583296413718627334721577437,85080734143402544896157597950016791006,10385831793732464303987615941829087,3525793483219698919139366248929,93547211812654050715673109964351549161232685539811,2535573237251068084749593453028,75109576449610175839352366977792909797,168832077873166113074428949717641896424,127329805983600133456912804773511416240625627324566232833489295960899710713731592917787115,1897367386306396105121664292026889442184824874249135943552013630381376842953335293,28272977267301024572874073565406940015924347295871184570546844908281602559]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 56297776672446502063667712700107632361472164364657415356912651691431796674079544390830111609763722123067076521208546659759523463681152026111701385961076341806749500743163055956357296606346972847284172190840131987082798068264646349277362756210616648654011490904995417669261004716142287448129342365341613644174563925943362571657705703089251762642313000232468060275019116779407666584611820793696769736424724564422639552101027582634505869859463922175015544623497580070024917141214172760579224887453683485744146197873451585718957138792912765282235080467111141207744271441361672766548092686080514194071079242488000363387488983099005808418148187570030801575069284118252620759131155639140774005328344480786640132735758892249590684596332582780843733770145860786113129266039657665271073013605623059522665279846936083076679798493738179272004218555646278277654370637882238865384035755596810962100044842118695337624823358563493963731356133769467787226355991659649373577252863895986169525837502278576306561683075446282228309360994621757731073470033424474921561558954874459294637110008937017567653328194773527353164018212125038442080213419234255796139816771807636227395426808160977780625295998800324900308593414116090721544678612318079565139688028495079778941812887454777765600395515826183283254789738412112724442956079109792142852095763197269313972110588899785862998319464066544843459990753685351285118680367213789035744785968532552320631912623158122439188646136949456154237844113951323409435652032417178388329566569022220824223798530822014257761065384832660353137822980919664340880352735849413111441792012278504106697555011733613952676919247861337483279887100396949301615613069266689872103687159737171105914684022686770127386555846726137723371138815626851885149532919422090018050424224173069485599365010838914292496540662084677104427115540935697664323806234163234100363853874953992423758711267138346014801383870403699729825278097818664986835910625968319988791930164877574432595849304294197925984397149333559277074791395117567462037181281834616484519067496283498908156930728577212192622914994624793965747315693693752334923842526001356182299884606109244166640359057525736169817332276435628736432115674691248804654403989778341765572569302704891598308562570756596216828898303895896382764506866296063926692109009827428930274066276685380500370271017311534349357767207436703644525622283429096718820598884280688237431581622171779416928695321172843816976573943573684834022951290229295152164044393280952625976733148301194025370594735954927997722672986693259460757737154856120773209785627328728112417346784166485965337690995461837282652880744719007414512619601192444548513446808116014106132687476837763233433729929291283642374452197375983671564499463561360192202883491603538795108098686566962515433361990772665598791940016796217675986212177431069756763143704226439465696826547781675562423875587749616940485884)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51428246223544764952260070282554502063688164689216670308147784,20771653644047259363446350805934679,36749301304219057398433,170156843293237846223061019428067943088,3050424501049752415786249102015,252571818856393613757007678943158772443,2307781390870665064049204208348,28558900523671824005078462306886365,301050276284162521898296030,31436548934595548848864,85080734143368687593267697176254227171,252571494337902819915676777259990655717,4107749086650344167,2228535091960331296396007842536,170156843293226965004898459068238078697,4107678717906166507,275662536672268804435387119,275657519067782373536703216,2069081633325426739111019915499439328764671,3723878399124258614872790278912,421298585806487368774666116686089893105512839208565462180063814403,257528356446190115055903494,297423793973223808626893575,20122586822542685313593388487680777,162183666145628870042725544627421127435,37783526016212301488909,20771713132870466843797249593385746,2535602251470738833652104241939,1393962083753828113162691519421516355674901,2535592584787088897419703755543,51427804697197680465462187186897883723620279356801486657856280,233350430385732287898362651,459410260377588336681722656,2535609509748077058486101320481,307095643287906451321398051,3090490883059096515831693214859037081713801658973081525758157458421561537287365412,28485069849815329579813,33208012896797813875494,27451998048305802027815,2535602256193159359715667911464,372356974671531139325010729,272037974534283957713117994,170161387157173929478655298567134978859,309521760167592156693439276,2535592584786602458078922711853,1393953442392463446540549773372515866845998,20771713132877993295538694637167407,309513494891216874286916400,2812717047605735539791866274609,2931588309728621241824291496755,1393962081644299037503198692025739050427188,11419310156886721759817429833360967269342978869,2971207226689175993126226371382,1267801728500530172937626362679,1881891329073755308344841184056,10142413177600879592782470374499129,10385831759876785952599403114963770,10142413177599551355144972179088187,10142403264405468647333385704088381,10385831803404314033122381105374014,28272154980699751883638542625429725163309081380755270386257434513523385151,10142324021736434843430602916799296,22798626846204369433636498041348929,85080734143377149040987331453011141442,71786750255154611560057517348058440515,83086648671658893655237433166733812548,10142403264407387108710450132198213,20642754292101958080793275602782096549443114633538404921552011335706954896629521654598,20771653702081897135269274846176071,1677063053379229767276344786160185313633097,231605493601892367430766947174196925775887624329819820327592681198515977921355,278652986882272794989851321219780708040657664944477705625077887090599609443149,421300193038654023570819348240800468997399030018406058587287626574,85080734004689179900673186410368115537,309519988901836724865344342,307100217071630416103646048,28272896387461023120954693950963095137930222403770003780462408582776660873,1897367392380000293455640385917594296666556696348015518959482213007292776380801995,127330230594074280602772960061474456824937829318377417090123691960726798883895980038333413,20771713118368079555063947399734252,577747681917974878886356364079609384089498772528964592,1897368297006290587043420824899136630370775649751318527345190724687092603200218109,3451292824667671271440986411418528868113982212312680855667374641914879]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 12772508829433301281673213109574562362972949434981764296331898607477537061787295514814864356392050828822043062088278836668739209447677354293526330924232871159635829075735704864110551994016930861605100565138470958593746939399038260736457214575326097928107258720869478329925827132873944424194434076675611971928792588385860011745304185735957210248121904263518531686685927313811829807536254567839681356711512674830502423380788648139532652421605125294387119501311229907477848632824088200230397522490491788493833516609826318045762707842868847822704533748972512174649395125772641908922331152075774758512698819636346422853772905673310183236658664366100426893536184973389873784927882002098958192245950170235022539101484638774912006818319841564058845428331150259546109247940178322589522200310795035554412602244392685334531807515363649618797053831588919876465756214321623422806814444450074910088424719104775719834641447778891587829528854040203490683046072491405746793043367161554289680280817718801931939963648126706062452457291431518573842695814236710332770884267739179460293770411213080841520853145063578241269794459969070562850507544723178844765370684265561654981243237959266760024487402048536859245309222593235562151962119872073618282787787164868459877205538881262769973365119055822828256907146834016297717517390320040597196703790832480607317889490262870461914896041624780590933322474376567668854986774032340582186631666648816098976403778026047819136710688842357073820691295994445486442123286568479070358891744441155456406754495221780644000899057596653902739121126614610940281247480442331347542401634372807968592143592755905355974724150386575658452850863459208535349976311555727157685093656740496702340376044320004037899461311667117285563637872538581686599037386848334040400084641774221414634555839096005143040730551928943202018602930894214976319995319359436972177614866191056402015106866004461147110979550557725992163081554918621606800409416595894632976718309584897879940390215030796450402489091439384665945709053218993211034061383439882075735723023499581343955049616635244591071879451456803827782685145890495320764975899068806214319540753153592046210370830665880738150381386110098292189696232729159451705405666704419346936512094946008774743632096079081659064073935284671146883430536992929659908859703954159946162496058656930079425556831152969838145071207126226624813702455244760401205245775193017478734468657087335256088055649117027795213475927258066930091985689198545540019013695887837762701886629760083045605502114982166850287871644319890520965688946408399965545431208602126750835172435285602479252842063723137046311647280636650634593883053760946102326121087596006328907449554839097717136227916332868244640722699672019686359777249442924174937680201274399880928292937361581721352818578181551816220328515220363542337319270754291518441914611992533645619063929660290914102707782748930196720563281695059272804732009923269792498102929046959022919100309703608266670279407633666322576008446224963398349717963545895447731576747021657906272214763967496072580139674379040400066899402508494016706105158686968870735983445552359953402240820761228753816612189695194624104899551658832814149794110930826916157030608825485117)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2535592580064181927614629717006,93547479476068864290937742146958877852120551203961,307089591692840209402733715,307100217071630416103384221,170161873865671311404612868610973443245,3525783811222792113367361430742,4468072241212073176,766338759883163530803157944401892995744800213596841178,2476177510334555939558418130139,34156845569445014835367112732189917,309522645665335493895431390,307103758846492568337294566,307103760557867024076678375,1267801731894731082500184089861,307093724232047617803330873,20771713132870466843808244709664058,36602375751213432481109,231605493601892367430766941187520308559616701520001981237604350463734624494940,6277679483068732554074903029368541848541552271214680909221,85080409535711157093089782210996250024,309522645665322302977320362,2535602251470612728458585777579,20771653687570064753200886695536046,93546855000752144794599532481074126074207052703154,164844231250270890557362369942523749813,3723878398533872721526152504759,20771534832029732834622027622983096,210375524880676382836041145,207957673241447123949757882,1393962083753798396554167931040392789566907,180784176036588914836150370941794526653,83085918346412105287718057150018790851,577178715886418113692707796806582042568132,276871759909884330202277317,304684285605361614123312588,3525793483662492838916586087886,252573441568004149662038090118461302226,2971186666981141018193452115411,231612009551486273810485429274242989509283835291547700580091049704372204119510,299839283870492569139193304,307103759260823715799410138,276875449258699078823486939,93546854799280390100787020891812890090920734565871,2456268906358843221425735902704,164842851957263185249518649124270155249,233348511491934867213952499,1633520197175838438906358083278916075562484,259947093583189105867466229,24339961226686310358480019850044920,11062411117433207725519447091063427819985872383]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 226271057141236443030658807186842350570520141930681104371938839805355034961012822425662813626348079070964325124256393958932490343511703235610007169440189037363343236143125341470488586280153272345308984626971488369982312632183550036911343340124554444796171754405421412268207465005337342527362518006084322992545007581070413969108245323985892348683379831197449795937649826854727989916756001902271998362736294981834116269127519622840485858231089197161756297642061803569147883220119970216000947564602125291827283932549383454435130230132109202304332096257151058805693915901387039971525474016217848573188603331738082509384139940130522012990082584744978447461452000612245691170142432846300124741824089643625699605044969715081947317968196341121840768942627900176579658873872946386401678241675097955038396791269209924151462319424246423842541127096922830942889586395327933920271136723690043736587649143403421069821952727402022355145417502432190097414411101579816068952130899556270671139925723289933053743441239098146513909289984085355682149386124571310533272186659889764125666270768575110598726427474859385345573187794279137464239120670758066333124591022228943435041465129281407135761780837349548234098183146999244685441417165853365302786178372787585428580148648983130796186793265323375487807301010024530594191862720618224383324092704994713133531831768267369538572821118128801825068829696087581800568815779387673019323866915570820344296759682876148074885573091950110773949162929025019937865665551736941014426606247619019898758918470254106589344185762601700488584979978927041021545244867835925782161645177604358538478565263872186927236438893800332873722320422633539485787762507552261547947206684864492494972829493199452859129489891373031503797422262855721461967699543619080079283843852212591569525236239119175397228384262275380668607663464058307645864676475275286320739424479098038219239671615973682143767720308455687784357152137208541451596483466013221971432913685928506310266969700569461641868597650398965008160730222463999015181565723922529768905555108267355248538805588230460043065624893788369675270627302333875895093599038819237943942651607227424815764813002659378758284330446143523454806478504271124460087692126225647721596478508478774869179873871710384180242530595649632186632490717328169788651943022101899670687132161587064836809233172397816613472116696134282039748066535641347925502536274476987394233551080483171870214283108106450263139818822616926573517943375248587210590660897876844358222947086947178742796238943166205626477172183853106372580113429716417834928022408674158989506888721849137654720734533840239765427951331031263300024145184346384240320349729964436669864883000484871175740800589219070324570293096815431672903559803026583799496457739889101876009584815814546890747888582257544504749174658982061938852354683496705008479103321435871514697454613409831561085876442182270944513680388387649867770509707504451005693303870409692651977726457695795495546805613957859946877245662170393282617678001080419116773447475897712762487216541532833129435404832090150033471492160170377222189346498020018924402924710944619314733329321876)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [270821817014423907130975744,251482546468226288100484611,70455412472758985807693058785398695432,309521760131525973862295050,299841055262329005497689615,309522645665350890280363539,270824768637654675441985045,270826834672990930912224790,32617194543530491225623,307098446130153936842040856,252573928226992393678359754247381100057,27451853933117726172715,696981374102783342633197723359360650716716,24340010752750362258767647353644591,81756933848534357692519516704634185267,2535534550886862565072977045051,83085918475215905487503445102160291389,696981373615975810048128034555024592479809,24340010752750362510993420037793347,686083032467129923242922346385419213612617,275661652922010084656326220,170161873984474864532087157241419867734,15659803059261144665185629627655767,224882635868984435608430192,275657520292891219922822779,11062389291507245307325205761351788873428936328,2416730996874286876269943760540,1393948787173514096290992284748805253244578,6277679483068732554071579229182586998533929677473021077165,24340525741858417895026015740536494,5442013464301227563433993512403014267075602105,309522645683363088960825019,307093723763662261440521916,1388516896968808365846971919086901710825165,3451190793542450184106858973078691350198926605385138125787052280555224,170156843293223335866220325155512002265,61149518437970387446862592061469239002,270830672514492581113636572,252571818460249173965397202936419722973,20447154954256502023191889649477343,3819448341754455779,199392961962955412395102782254962550500,2139403409131369572242070611685,276876482852898320895092454,19797929663123106825927951964874472,299840168900026493046499049,28272990844369573378074893831401509295608645454836641902788958588115003114,10385831787681637027841510403778283,3723878398533872699523302991596,2981110748332759654290761328365,299846662424145421335570159,24339961226686310160317237124540144,24340010744287881575528233358894834,3763492480381246631096749008627,1393952112840028360308756719124138023069429,766340951600325415819053227125008430525043324426266362,276877220794718876200478459,297423793991242609478182652,3723878398533656513543022618365,93545605957546613686480893209123746393317719811922,127329684596398244957336832780229244282220133607323369996756306580771779994878783999879016,658855789679516027588915246785390812211049,3723878398533818643129607956330,31731822944967077963630,2357267557714295065875093497712,309522645467177119419148145,20771574415885778351016849696008050,421300392557298513474970693155832767757194579050276357512719411060,3451292815829389422386959918332582034197401876772595417190169018542066,696981373615975817302716762559858714617843,1897322155905028710738686853963256786523654361288334820467179833137216921493186559]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 3941508892894147391318586004702189684322297407229269034764762886741360039621025962759654824960295208931860548687827845925104337575892916389766102602502320127674279754273062050492911037212494105135358922945052053389994532298724833426331765073274291577754733213592478027108768351857492016475479855746628400950925386852078864755434220153925648207770829477090893128026204207975749885726342027968812321355966857277055113701496918715538080498475314268652772671663851976385033288215304839765885780563428142265004932344255355074461103842479333847274483649510262397982793221209440537737388701604564631456975914706405899054338394177321920210620029214211807577692987667096855270862304759647851545702013293647783843048398879726835848026799694612315054610341006499812814423510879959444583829042236537010181135571877230611570991762659036476150482247637041095737484469385119510858434693648816212408654585433298167442353302344510847866809089262179464017918333291444631070538410690628328833375752215509709063979929238042774742816976061260385198711387424062415745884582201010596191597694030199121936931572027781969011635892557563709688868252963987463856298920694264961908146513964248040983752826740701046127466555078590044315373171711081814839143661135084197492107533759598788476456096395094491349477218698192241516629513657772044231318629339268111243273485748543342434224835824673352417229788135896916805460796629582923703250018192698378489000606567601503703418137524852695790060452245045451524954177800914466158187328475424022344959477600336492600165863711084660196491234502580198018938555424695898543260276957025135493814148518468659601758325804607555694510797473294422931375605666497762714301031973620597695112434285476164611868345146284683716721387183772040796887083907777086121001080446474202068717546565115469327913630708219045049447004930398601412868413791715268416452205946069528383816025437001496499195773510551500573692820738334874102727928027652977648372388007522206825068207776175258779734497958174904911890407888192627302048045370729110342192705795540287447998124153852862084487105109731076936116354579377685666287629331981625982585429435639788642869455541515946886347355154070203264691070477297739579917480709310978883175868561170171909251486015063195543594793878430828473563953863853652788560995087550923388230537570953033008832553563354364877497441188171840810839792601015739991910468060978908638608992964144130865932781476541841922804128458684444562615059180299719703016165166460715737624958331658964189057675689306789398374956738143516500993188023242684811718432769446895192347752597726747040402631087640917437665843772341789103028061454941373865580433039285103731702765475664996015211433470016838579291205541961341125452637624677764797030148955170794045748128605579338703405446457823766566138025776059499320021977755648314670083522937601614384917504152063341993597618711898090218885355272687709678834576978084621492814248185206834226564915215023185015095481593127203556376374335170788191519651503793816343947063104946264525709992978552862952707426256321763714814256829333711692336944604654996664442122888853348330896169515617598)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1393966071762264652192001825802510364616715,421300392557298513474970693155832767757227220195196229604831307801,20771713132870466843808237998778394,5709671415984738177134914958935709228513503264,51428270575842103695675133441874117157860666387973187367249987,85080734143383199721626390246577940549,696981374102832860234769138515367879944263,3723878398533656460770491017288,22828256795855903285577670248007598174264236430282477837635624860203630441699968493647,10385831803403870842890248682514515,19797969280834093634738913020618836,3525789855851890149130914539606,29856974723799454148540266781780056,83086567542020479491331627350391302233,85080734143412216007620714575462934618,252571494337839955330280902384207964251,2971186667128732985183248459869,309521759789182032632653918,308304569089632041884657759,598959444283777679003567502703764640933986,309522645737386494085802083,253228318989209752806616308317693290599,279289906697023172663289961,1897368295128422453661383782398628320947797615326638000350178010415316395193444523,170161873905292647102106440720583698609,1897368297006209759860167759985085792152464215122159711142720642811688402700642500,1897368295901849453015144200827695269233308784512139525081945441454080520824465628,1241464398277624281880649189913776001689821,1241473706686727405538906238790953901795551,3109856503562993133414639053025,170161874004295204672834569261884516579,2495990595001978371718526413029,93547434792903387684621718414057346867753211865318,11419370053896082181605436700882142357920033005,93546542790319365528134845945595120493809234225396,1897368297116772524185644260111403953141942822318244120130991842902260185333410179,2822643538544131416004001147269,67967498272877116436714521593879987270202243557772,1897368296233322008812118540416478824232499753186293528814511878276189346883086778,1012794647706753600581567454920760867203518,8544987151900981934841892583113738527015697951833475161826560559186073093737051097303309387475455]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 75446526648118676690650892491029694594801377500135785267355149898047116653897512972146171239407526094334809001858055441362726180340234379372597041535903766186174956306288862795075282555271779096545923233413017536518845664377885043084980411359839599366669066074555459258162019570309578287561160803311287110109589506746418506482759585407494050695224888372180606755242602121494199050803238419257073492332763878197072001280852902871266286810928574853347254069567636013261501081551665324575899642983776524384417776482195590491331731019520431444209545708139438781918601560714288537556536982567239313383915780214193863333499390593124702705707545038632064852212067348901065046389150834192675577130305758625846420496447504883610286852233186067426340404861716480319778660136538623602111323711462945898956231499333892321879414575998684373326160998285804542883641956269388450623748099489803401673577495893199726030243467063413248347862604921173103282460855172908933710026959118530352921378746490682564757073465966887951502819860254165039513158745254589903336650785834839736876134618189820702152968497447348231217878213036386369108445660322606649602601669236551704607097392282288241965564804573363471157498409417955627414563706900146862085258162467371120075613150817779481098186096104170737395022083212564093611040306750285746126320114459102831012951420196346590580963483536932173629397090139829394268047300158509829316400392794767303410361439776111967390594976628136461297544266392576793784047008253446090283403801980037657410680921105373546419663979882364833829265726039852963577614015704998576315212646243348111600554371863197940799261963977834555111054815596653693989587562856321824320972950378467141653412858212433985179781134448666669428030664414363945968727649791188184787521076212952851464075606565888787249609636970618991394950088363326206900661742935440300193454135301511783704063124829245393703124524278412191739785604100296866572721978563417640501620535199482666300984293108513976191460390046903957261446342654054200569894435989506875846921475622259668373556284825302158366135836677859834853959402157813724448892277551921851090937243884451490833456452015616627823566279730914093515354410369770231557085579973376989590062099102933925399627514324403285993700811356339333877576385599419728207995994912109185956650975855988776091395301099665042427943627223352913483368990839547629398333643469618065768081304696530689104468295429669637726060097687198325237571161319689682570077139244222517311204510177760184744093469146915557035623754925771611444766685905263695503103707772793699613477303728556155724592340797174370195613824590492497099673612032762831958475213038346772903479768261355525678913021745444932789143060138295956711825910010349018726547798672197468615210830019311566005516998838684002840699152489603709515906389678552980902831912754973600219263411088931677527474371831042239129584)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3451292825471924946255008750662001380671722833918960006073554429717187,309521760167556972321352433,3451292824869323179657887397333765596043786857973133883405007116479303,309518217960358054099692364,28272990799931508367799068373246958317557185234752262568951115311098014560,1393956100523738388681543802483130968058790,28272990814747477258472589390338331032561300178077708179628641826468965363,3451268139688904392950006346330319980589821242861941914715618838096895]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 636340346630210475525553247078104329546183591963147338771594379342348485892250299415613107741632320775787631130262365921871010833844674104799991280362597314257667812697804274094906741012520874244804370784724321072458634437837906737811541381337081390453800415311164475602867251233653654460560556528999597255309615903047159044282653904693559020826651852204857079483204335416425494144384916135303970162180984721269013853960859591852284544811416915233926535337612323005170524858400395578567324028258055165582389067035604881082409588052981211444016684253011087241130344383956678763729576406836812114456304095432518488905407218706497867899482685188364504731531927138730751906658981610297541925932884828271515319521220737438529600587922740830611663723789362819434029717839557709764267090175596380270838597003008538016345581757569631656157300510344310693075041511499847366906101267381879871193357518752606186633783072203199580874571404313364735646958536464537613543835402795050715936660791155951622528098144737223162198133354377494692935567166924334431851571144669514618329153909748616559533434525385824845415368942955253445912864303085857980864393775361739671845516428218529946304948950871358060374802319691933650888850547024139551711814063562009403749096264624020233122684433128992828847123896101744138578476626384707052710242033450977270856556340134409717487778030531601596462290726764489491889533109383276815792577320518590282230066759902019671694282600909171634441773164574697014982831450324091922193337729187704942276119906061884570337432959881326256146405002358598486521172774795964731244875383129871407848148302413459835289288799118017975255928841138179625650610843176748540240923716578910243536757017086502827476955255939719675055048136690201385090613505421561849490700963122307646320216571130651754316334127181272956063152693104538657455881243106378316857489091996200649516900121675346812243029416549010467200999246256433470734501308016055608502423186356808674974349266160754669059189062883310542886739973728374471703105106933222526795545534892499822095053837709994945201043862400821628625339357932701676120494657575860898678205045216098054450594376284100556324640228483926308725719353928141168566133550134476452803484720670784579644878410049224068184592411501275689710694341820459134031405632938562751856912013974768114651658142578738642923373143757879262990731889062240691333575225783469531960750791984242529898559465830013117859753445016313396752963182500579007463356981294570958403114902929935773235764415783243845300622861681581053122273954535820450177903015978901926181242566816695144186694906132075284876061514604356858826552860464685845032464227496229490972409806623531018252697880051863813104936807978680001029612325113031702201608386860204874031678792482321014815918752815734030081725)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [170161873895381868657933032083500772363,2535609509748077058487980174348,37783417923224175553552,259947536305046874896706577,170161387008601777228370880285619727380,2535573241531253205581731507224,279290349400862145136536602,22068053988432650496690255896718364,2535573237251068093545417583645,1611755414727234872059421899379363935595553,170161386652035149590670116157963316262,51428270755433251857162463336840135235871047262800713373101107,85080734143412216007620734373381942327,309522645665315703492357199,696981373615817339209939120385329359105113,278652986882272794989851321219780708040657664295500019430110131777482726255730,18734890971280683338805466044229316022637603958,696981373615926283982157780998709385899127,45059722963003497690784948625373043839875398539528544055136676212336667769,188998372617290706284073803664265527603971525723050596310900581862394551536628224059649149,3723869934872201469844639755397,19960000754931576289883107172822187,85080734143383199721572292067951684869,6277679483068732554074238415340902561739872525107325742345,20609146729635817703698870047780107,1393956097927490913326374145741643929136399,680636520592132038016979820284234238831889,2228553227175809090344280403218,34156647478486546852604745595628819,15091618231338199465447242972704020,281709381649680333206662421,236623192436027309347223717750246616343,276871021986040802896424288,6277679483068732554071578985496564935769277863954741439991,83086567542028948170751430060726693371,696981374102832873534429055931778861936124,696981374102783361977044017006524458642942,6277679483068732554071579229182586998533929648885718756863]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2104917269740934825028685031877720501488528867560006443439186332380601291713507804523235956899639297803410018504092942051091005106042760752996655762533511864313619578032753797558230229857865283286775945794591995949890130496011068984491333699784988442816773329716749220992192263326444753285672982900374651007196736105950819870981129242729992543677939764477101783245329337720174596040539653028136480412927453947870440303021411029140301935336240514909971376065992930613159903537725203527436131582626070547874110802301877928066934512285421816389853471068710618547680583078852495819039503130009020924592700858681673198135023089508923124802098936666786770827257376761227917649170025184444294848780869696196993580224128162834940332943946656244794033702371926403661330323843955509915031353764918430286060415628927895907083876883934161852074472348938880550900842820218590917048769910555741273543210343781712489503505732611508744228062206188361680827381006016156564167756518646665025478080557729629923404526508264489534682091876247265737499501051535586442671744384429588367981518642504650738458619827178411060514612433044423287993191114566312448594969223221269264244039383640452276749787653556492850405541921942562889043512439417430026666815431880419833240302726407789679617675429490980691062446945028301400809303646526541636718236998307601992855461623272176373345634808512045651153274672574710678408802475303918903724747230160045164953839341639284123122616193312350908186599387364071801286656206347480656834073552994889310572910706626774575958863279816511238184111245885264243950280850626943764365546639631318227950118265910868366764264132370254846540058210479580724853695263942003394176090423691282833572669455743172421213900319534370159803308087757501797336168483312381139749015190762322656452990912389203062894661025619805981792051784169312656805893425438387876197461350092459657498020804626522523227929697243879778100835963904133363012175497598262613915613947420217692477707137046439551011623672607143920617000060648312594115008759154070517297005405866777791780038155154553041154388711331178434534786622464765784758072774629108677780438503299152958885063453701026981379850606371961110247368065208421074223331110935818393499105031802086042026699295389431623414474839988697200495177668212670168294440156214069881932516377304271626407768111572597768845739387657723683617705264896693547132554474344560811664095729233209056715087969217233410166141328702269332079004754225558198092664844939100289356382840779137727494861870702998645831554096625909521493011325274090497161760984646020873566932409204664384628247415859812564044315854030963735621346056497522589096717810855245214019241968450980467153727046260615870362569560731849097733142986424177033942273055250189526271843980316339927028744552864746324803230753181667510728682988136071359860046889410231735939288487733663511584602280086950908634754863863123522578878105766975960774690490789415487476820696352846113918617829113960)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [10385831774383895787981550281207353,459410260233473144847773271,3050435389646270299072333753944,766318296273038641854440794127998649241624655780097757,2535609513289851920640214314719,3723874771756197669655498501905,3109852876785516261938224770891,6277679483068732554071578985496564934588073762487322718132,421296777829467248484458918880504746017133398965352012349531140021,421287938664849875624142125138245654819028801726896341047198003126,3451190793542450181111145501305164442142530423789497750702226603421623,290168320431994189867560888,275659882268902548737273785,217631442927400348351377338,28272734627781020217115924487237131221375148508989467421971590411182845883,421287938664849875624142125138246222954278671202178182151672868796,421295170008654671756575110993653225661169459635418862277314391997,51426750325299057083003383687826537030946775022121341248516030,51426750325299057083003388341098186877851067479259711414382527,421296777976658656136062337823141608140460751335733096475509305280,421295170008654671756575110993653793796419329110700703381789257665,231605493601892367430767030982546816835621110621504647564038527943787707248578,421287938664849875989606737448442436991896106868194678146820124611,167502525477800362327216208232658153412,5500250408037395367987694639992407604370639929947770566006293796925381,5284570834700190249630358519296250558981542774567445986157464914931654,5351970701368066849117026057013799635665635635623797417360223940554695,5244130914699464289938357996665721112971087057933635127435809499557832,5459810488036669408295694117361878158360184213313959707284638381551561,646734717777559273623985843120087936318159335086250799261070536650,640152699548274449455365966389858534298228391623716479807676100555,673062790694698570298465350041005544397883108936388077074648281036,653316736006844097792605719850317338338090278548785118714464972749,37192960029468032151502,3451190793944233741015590421489221612253416008811134581357983080296399,209388625310091958612444475843909514245851542507336105373334907937137945247508464128307152,3031252380862871004202383954908645417982139028507673369250010351705850433371942865,231605493601892367430767030982546816835623769402014775889914340799580987338706,33647816052534278270931,51428098993213305304989746647273020915505349569462869211131860,231605493601892367430767030982546816835623770375689291203685106746850712399829,421295170008654671756575149107272730935204610818012446330249457622,3451291179163996757464797672416987410525466640250746477753432970014679,231605493601892367430767030982546816835625764217682968577494390340473467088856,5284570834700190249630358519296250558981622016030948315483565447884761,3451250032710899071030229353778822816544093712665664712026108015325146,51426750325299057127637545845383843253414987986869884174643163,3451291170324832101180917763325285857179492295179274586311172121604060,231605493601892367430767030982546816835623765831973926061982675467329433907165,3451259912970077216601833987304599633090891404280833547956468891693023,28272734687024206133722121357506823704097541864534944726710890689645686752,653316736006844097792605719850317338338090280319798661578217926625,51427633057697103485910056368942796281826340445405466000797666,231605493601892367430767030983277612321123803447390678524454837797820008542179,34977837320018503053284,231605493601892367430767030982546816835623768428270910551962374594826259050469,2495990595001978371716375031782,231605493601892367430767030982546816835623770375758620682769048206665860427751,421297580415727047283579636130190201313792180204762007319379619816,1393956100523738388681543802483129890287593,28272761587728089151315623233484820652272049281956476023796192097099231210,6277844108440127772964232014829495191170603109887136149483,421300392557298513474970622364469374490199211827390763090945421308,77466768299133619759728821855276119837611008110591]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 79936433792513088106994766972198195473361760878792638201959706569072324258242404419299704730922207335350902439804963333821565445419466875798298697320946815059034455215513967030543451629972625772080619649953217087073212791428141668527875664530582784880983256921062384831332911697216962933832210264428163739309321441632092925755544521704800839838033580570133216105684569915602756431698480536024843838907132214091394405910948620857238828426660900031353828617564257363460801374783050702405052180756382926415352381647099917231857483221788071142230945903364358556589477282207026063927990875107202248671117631353523575792865509613852749157872866512366475652457714406272518394924428324114167600091527918081944986577384956049373807942044329614719419771569839942368360547745727252317690798231284057475024204690961668449808726012000720679683519932978154313868046265428313965937464600418465528602379505428102112716391533263324568533591148977964479955591575233842901644593765924093971555608120139691982243822408254888399979717089947275821016503717437364177969540223287717005970434461506469992843557810911368386663325218352144779366230305695477718949063306990965882743261320975716455815412636259266465265154514851746990805152445618422717530043995748003416662623301569007794629384377288512958590096361053242771518677922620905283044719182660373646109909064254260038572907106179201063740520768847061608807157990091376923213348786185326286178836496234204443948834429672041495306364508208328755041905518461028008744222241327974023038308039120499307622487086745983718096748775656750008158353166589645825554481518499438948369618113638844282217464228389046054225253232654928013175159088242478916147369413782219042281905265665238504670275390357014903690250156123754471670757390202374792212409536121897750183343646763993848902318954008913355999246014391081673326629068120904565753242866966327764926032459581709550784656936093206409885074275611853189433911992547485591668054393901770825691473026396056290521517717661034600092508946907380122544136618663932068528035851597338031556970341147730169127487304181135711446049687130509446247599307319828568717413390532755836228493253238221238539973496441234166149033489477450224080058833088822645406229042523114544129114473557968412660509222262680956751382954503990633093321201337020866449705029169908015644713356120915236769808088599833174530740649097252360837744880466132774106521520444159301661081026714605655754987107939142185224293876019043963766268669035336282732348770673627060429982631562915179327968761943559565458103481946851223046314171246804910471731205352291195997566256581712184178665865960335523205598169633605407181137848213920855855000493283313029063372185892234870260222270613631052459061980850896636002888087619697907674206921277630824547857575186993804982968344284372654261829462005749539692167463358117487117714009181233352600507149186375778711972905156280200742726503088130055234931642233042833587014681184847954835272138555276765592341231906850134553868473033745453679468615866206530755341896475363030704053217874509694622)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51428246055913449841453391066797831035751207444647201299410976,1709747439026171532406990828078286173450275,11329758675101839467034392753931548105573281831,3109777922941762106782305300521,51428246055913449841453399707753656438140932860926431553564901,28272154980699751883638553586736671977004530105156883418508217025485222118,231605493601892367430767030982546816835623769401994932581954070290055549595879,13785339665581752028336765338693211831314087333279005398223654475401285726342950946982333472747754,671417286137377364256310380858448193892900382073702448468228747499,645089213220238067581830873937530585813176608223565170654651003116,653316736006844097792605719850317338338090287551733069971394048237,640152699548274449455365966389858534298228400626664431064605176046,666480772465413746129845473310776142377952174476801708878182920431,127326466636040315113876472609927337612531275799598904729132081695292138058708766537199861,671417286137377364256310380858448193892900382664070325217065349366,651671231449522891750450750667759987833107552276467366856882041079,646734717777559273623985843120087936318159344679566627266836214008,377257187873424867655235988152202900683641414702027920331047428018648478822650,81960117936691572785194138288384789293566941297215833254047995,3451190793542450181108221873380941403443005136954035433921961058283773,78947109103705966018552959365245109413837810629836498229178622,28272154980699751883638553586736671977004854663329458805645627494976598271,28272154980699751883638553586736671977004854782188634180101304530750058752,28272154980699751883638553586736671977004530095266665863159577814818238722,28272154980699751883638553586736671977005098171103878000074274930099663107,1450496941616790133738247206620087178006267010320696968314958979352619722135927579914893668612,645089213220238067581830873937530585813186281253777870532494930181,187009079671651559715452274677302576441331015721471794965196183836336125859263791256187143,2519867467297602304784335400820031421703990487436177261391013873222020912644763913,28272154980699751883638553586736671977004530105119405684992414604694171914,28272154980699751883638553586825880410293433038011557436616854587879239947,34015257187777440794659585111174562371083157096728529069978702810515943693,28272154980699751883638553586736671977004854356282852362463265817994113294,28272154980699751883638553586736671977004854782197097251314581069982773519,2786652440900378819040242950280049092193410034797421943521400683319524752827920657,45059722963003497690784948625373196287705088334518818831857738136379371794,152215023827184312238058231641702215957,2495977296375096620244014641430,51428246055913449841453399707753656405499787941047739150512407,297424236713100378507424024,231605493601892367430767030982546816835621111432909987364870297505568006091034,577623526370068619853477137452679215108884437732588396257358033185,309513494891214673652789538,83085188219282875150287780710198849829,301050276248127121098682663,421294366539632542261482023172766019463902118761125268209015894312,245252951054120384636087392799660192042,231605493601892367430767030982546816835621111351780332018955776670079876477229,231608916935483533830366477898211282515737889105557358287856474111905352298823,51426750325299057082954377045463752691991133518312414026576200,696981374021623993657352540140665047920970,276877220668611490638082417,680645826161727554313344698854611398046066,51428098936341526716122988665726910631760451781211608866271640,24340129601038763005572956227252633,11419370019986244439633627348365454763790741915,4238857826918198045750607131038,534840407879717262757447938706188101979333305226115319810294198687,75110144357079076757814538012160078242,77103905656923706592079835640368345509,34156389932549186780746050775396774,231605493601892367430767030982546816835623768266011628886012661033408286306728,37783454024602115387817,19797889998264751588655474400473514,3451274715279258889120861678316554530256041337051251288209811817017771,170161873984529272097108080718350594476,4090259078890051788814550675885,20771465502551239279057751425102254,20771465502551239279057747667005871,20771465502551239279057755720069552,20771465502551239279057748740747697,20771465502551239279057752498844082,34683500108955326230963,34683752310534458978740,34093276356190658507189,309522645737445873887752630,34093060229597429739960,309522645737445874961625529,302267762221753456221335994,20771713132870466843795050570133947,454573966659204268369424828,276876482852898336198144445,301058836402119036642308542,280504588657459513487667647,379611415068972046080717248,421287938664849875624142163251864835574542935627683014036224389569,2337507670063300966395765469634,10385831787681637027841506108289475,34156647478486546852598143961936324,22068380863841420268078161786581446,28884667045413489910532176971182535,85080734054259980406329507454762234312,4152253074679863378254343885641426070688861950283063787687911881617867,664311607286418147382338440656557207499212,2816295215745131765068677122442272465808361644855848724700132944991740121856487885,2292227768602331283677154713345747298038222,680641837828663489052670360903226650931664,93547211562161028175344414271512174780365220524503,1393949453491402769810778372858397039997400,10884048715315380482054882604492439297197519324,3763492480380958365525487563229,1911610349398018468600036143582,3451190793542450181108222007348748796336466868492762880619862943379936,127330230831221002710178687260134965752148173512544207315938304881118445759653532423598591]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 287913918510836182110191858074994614396736413180599950765332406177716106328479975413762634603491795025051414643031102377938320369127505546698564702752899648466330476218367190611510894312272378121456230205527820478926727463553719297304955459504884739290532682808736346253153694922539022277618603973478272999653484040093816272412425988957469383809613570856512613319877769779950795177269395296651849926407770995785410550337148213374440540588799083103514383883694326123229537860928535094938592934602621066517925288069105899844947526262379717826060841787841774730538410625260834568343444094829924548372275369682389979990494275389570449931918996848075473775793766248788908232486950578102232476908880092494337087879591067651070683408961376373858399879789328423207658163126645144487381769984922620938916720964177675337490536835980875928948960314188114069513616862094162902854942308399710650096415144647495713270575184445317861559465314823231571808821741359852896991657512146656718223997371916159489397297787218118101188340186887340809255646777264560746225404802244230351353747986251602406672991125272188074140690735170861445498073782653651294642538201751193165121768700744946125009359429064440731464410170907620523154791942424361907380301007833574745847713542842220237192605580991071104294439774750649605858552867226451336861306286659050223346486085893272380157520206202929905742734249156462004880112177420939742371780161929561457616308599666354263444464278809139208098297809748303850934193666659104897123707308872686309593940267130446623785121652812023611815671374658493550753176622267549539618754926855781501408020029106770385952029944676595947192786366938096718335445478560964757386648411682747878205998439010083480628577037799977585653683606508638672965199056375508059974076887486429663773337530360481745181345207651329872362148455242719699745856944334927463043385398773752384075208752018441511955648489718234764171019211034719851803589761676908790016256740294100233623870254386653087774136965383173958294344805893692434594088995608087137236606156964774763478901733417032473427270022767079864419567131882628889528622753535622174366198039738381503317484545502357340394439194588449762602624264543198663699246800759541084165852577146399861339931757558899589861711333319659442085366601864225625087463960269848462605328118980490095532002464551780530320920337452481880350559306824010791190997700070585176928072851948256929968846497259053502354827036553394238623272100539947850958368900443693420723803507380981436360560372022600308979595932075945708346743991783015383898721117615202813554204674159658566039791159708334793555073490819699997753106419386508670537714642256543001775635161076404803723274595052717036490129253310164459313359169979564375470314514518597826849949045608395127432243121430942325759188829430383976891714726207084920611235935303624241218865242849920672540633785853961444498331214069197583606394194276247303591939110782863450176677047501969037267654019575898293650878694057269166723793578693436188054137100803016597242322528510815326566578247073204224585456538668736876897829248419694322000654571874876072030676043436855588403335223441664510602957413231715066317820856467121712280188248049412436532145099729832379645)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [421287938664849875623562240404276257906746623551496566480514363961,34387865828215995052719,2535609513289851909644560052912,309521759789248006552531644,7870416797987819178001300456387280,309521759915375184396989321,51426750325299057083025166412581126939512723454135344579916700,85080734083962072670065058521260012459,376352562176258334878489339831822526403537743596369850729122325375929541243825,51426750325299057082954379039305944448234447358237064421094385,2337507671391592660293560710131,231605493601892367430767030982546816835621110621564073525759701428797654053877,2816295215745131765068677122442273196603847151536683384007946063771870245641401334,170161387176930189171688992230809023481,11419364604060163480143036552360793363070268411,57454999556157508986390292411363141744172883055923114233246719]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 144598461638123034011928506832624634586212733778507302948859021555670933426188562116632737004000484097622882656295806565330609285597921392877352899259353242699367760863662906111917328122326868743015085951279094040841950858743199582737096698501627342092775978219028236424470464606194761323813348944619772060820968020674318712972460745401994588889000456568995119794680672304801192904261491870429211670610735527827076528274809638225256121067691582204107368564671718702134846824983680041052704550582515977151642369987999755623619214071710099441429837548784338079709942913149409219536730549952122340765127254509643283504985025638963145667637453444606427053805087766090720084320904727842975971843854533562788555770140450099956235693707037081328362419443087027690753491125256328847224530975493556182176446735117008601753428302379900854090322952240234921276691575888098995464282944297456352406575058093049152342151174666844719718897171349025175816493560821979767632460997590219770394155104604517029822452477200164368530233111747934666560761560870686884391115278950614169193604547844088959919655278477846021673231377768350718722477247633802870115691051448620114174937966834433450622761924975843380156510232719665947051666299282594419841508737303986886833037881591814461202591104871920871401804641637287754477721896826253187727309907193287327578046269583271250093689851337879802136748396260782705831158603655546690868170488838272032479609470053936292291580090486879559556839565652574606156786951528936447889943675627714427219587883976316294391852545642644147361045926211701428674100066527106040890614389076196708696221032042457932798964169119263971962876831903864805536270099626178128754103892969666151600143624421589888835976396781144751540276667669909324855613246784043729697573461114139599175446174579594046083215183516535361167729913383317894747126569545068972309689912680448077793756866035997063811555301522969965788151890952594424544777716396990026556298006071569439877603195387468875512100781828593362636582784686685460834573406828491207639544883743006341285796147556910637794331151033011328397984101318676385255405106960116947168662912162545978851956149860881646924621338730798247299979247159956884807769145924845241931253413898767324879983013712521932748594135902403318951772503833470672244680235445618813767949603987272180338298097284828328168354270102387395854692326879182687975202945358283777784230136585545298102516073084939084535114078405565491181719096778487493863635654284798643818579978193921674301736502493941072697639268335162291754670565269600756332414107940464399253729552659608548297674433609114732285447829783952624723919235904362703018504246799013603477144715953550925705420680577078582817954388100346550468498759628957112906195931332007752374743709719087588592241751049688457369682104847318141810114857627393764319859185697079170758998899010854612208691053688354872673292677767500091510659539068529235398055197035505)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [104510035373382395821664052612957919237990045496323,1393965405769062916358486507527919856727044,231611788776469855892303530778384266113449708237981658990637096830166595712007,3451241805188112464999652534365085801253537259347026629295339773801481,51427657640486404575608914210423371002330929349501193814979596,276875892503038182474822672,430394269459054414750069777,421295170008654671756575181774380117604598111179520721045896999955,51428123617904954463193597971797460430620021046620882614531093,6277841117842625402947151747297984538090544353196448330775,423142632894703492829918232,51428246055913449841453391066797831035751207588762389106668569,20609146763489577593699031382406172,30831778309335906203772261802816616,1897367392380728279489174862008937712994481192977851247231487932431243844023923981,51427755732175102907147936753475898456563187728846068890121486,1897312203586702273992843517809023523517429926918539139186903059895633022104286479,3451282950234845111591502742796296284420625473030590315233405964301584,421287938664849875624142125138245654947774565812575889636706923794,3451251684643919731022140607373098917745581144287816971619171461674260,421299188530856596839120610255643786404867492432675892214518166847,51426750325299057082954377045464010184728820992808189424317771,3451258267465642554905456859439531138716655504705506146322002633209164,3451282953047354520899252424111317556427849327628523451242108876141902,3451282950235041280007872742945563938710868215838166022879423635567951,28272909951363928357902110695094243006464228251044796634250878478569092432,3644650234838872595242509940050,421299188261089490795696702825025281730893420774718966198652810580,2816342263238412145496236206732520661095678368262494412418235655930188401143100759,1272149491666300455630629935343632341795548090330330460,231611346633296791574831679427798491305727930458314173101121686236417343010141,272037975092747905303885152,696981374102783342633197795423546388788577,36749301304219056878946,1383072381936996606557047211209225657431396,25557103902333738253865460967060844,19428912361976140782039119061914395847229123926162599278862488192617675149225831019905,2773112635984218767575747278211,231605493601892367430767039972974183543502332430514551753826411299006245385607,231605493601892367430767030982546816835621111432909987364427647705393014519179,167502200899823163720375942702526018956,34677824837069334918253321674087124623240017108089928472060927589256967622,6277679483068732554071579229182586998533929659880835036615,1499385805048817799808689903141912655630560183568281828757736419006269714344089588360345564616,15543115057522617881372562756047036629771017478357810375367377753206120940865651127773,2327189430806708155599513600560577166151311907585224877686657700421471971029464575]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2230753591000852851902509234539831217785056846235493621872619895391614884899198431238751568281960166602923166180979689030108421808277820129422738109824266092755513653381670475677205019324083916907398139805855212781540811790249254095719586578980216998736791646630530796820216888631666535936527612756757151321858698547479716027424040776395239642020598118582294671588896749538913009322784313449200995183687887164211244998627467745483537278040706303992586215885973750724614408852671510668118081110118251515436540436237475594030809437288070297468967890752593476650401305188303165594591010127274988147496338959062049934359430133536162556395672545347191175483476971894315226589854687250300504510618655311908250936106660806892587511122599059238720254897353659911241757059851156697720929367336191764814002894908942991366777515718746231381237718406002016807657077240085307217339253726421188558758636915672667796155049201101627607387636641930543329512786367658132032372438154952193767471014453737454297118321382340710426805250063274220177081159959195652580303395934871731474450366300924633002068517034783237065710388275167433157637915654038113802852123819872664300104882991496985753305897086016131804432041409216964591973994564840299991659028366365307527780221356518440941335567233460192218253917167852339362447048212717795622323368191056806944946865872648566055413348900911893813561440771508191557147079764658254936660641632559991453978859658205500181460360364643375993632524962204915588219988909694408610297272801998150172667937285795919503249080645089916170085437175047618643414828526097414874053407316151156866608315058801208167735851238014429486560675238582628613157854373495901153993295525261096460032373962218354902144918317708847888430450163167471920145438783768327179430281259295153618081168994345597334903130905994312584361069433210693439179426330797062661355235259706886110770497108330897148979158036303719341308569368547237877976152780921339880260260839466572795877614407011479082870712415941429219803063571322686977441008927701573070546368118246197110409091755975348905511703089063875398563059325486322345435758346324919842365284900279538909915025150688277938747898260466038618459075117748668720315742914495460931345695671644720194440615301400652351958762609176281039641317311758436411257795905865768164108265142189755387301317422387503423404892654353748110865724408490367752830832994658979493292371902936982030308675051745561460070083480815479466572745078088053800212914339804784259929357418047605041079110261748035131156662411867468931974916211846044607064419519202291271448444575473987689811039576952679308419000108904226452721366422603434505153863637137659313950494702990781291108223507989459263967503047048579732019097152562473323436429660997883245742734172004966547118692720914752493895222104684101473439983066618378041548714735435414384126673998903044651967040539785209943219374145419874453623655286575966714626059250068125417468394379149960)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [421299188334685194986873821629069442343478305138980263175625029356,51428123564033273360357850955350535654281470800593381114164974,51426750325299057082954377045463772500241278199834994432456640,421299188261089483487965497827494583953923605724153448784009803713,277154422952948692408208216586257217476,23071090407384119419442602987047096039902232486257879316964902821364108622753833072588,231611678348552993829870688748916262956943879198493753956418521433541251610574,307093723763495131378005967,20771406092311309270814708232828880,217630704895485827718133713,3451269786801307112517790366673278050070694803467128067103037024286674,2535573237251068084749324564435,270825949229275392853555156,270830671595758262499817429,231605493601892367430767030982546816835623770213430002284327977324480387233750,3451282953449260635546712733504674096606422364052268007405293472233433,51428123564032907984948518229620984733073291729838467131029468,51428123564037292489860510938375595787571440578897434928658399,51428123564025600253743520698923207763258241164321052488021986,1393934830279558335329742667406542689482727,3451282953649956191713575507060965569316317589117843633242985473161192,3451282953449015436260174191287336761082078314582889009145744095885291,85080734143383199721572292067683252204,297423793991242603572082669,421299188261113437500024369669340049106877477071996028653369473006,231611678267650116362661046132155445587635350843287241922670492346967147853812,231609027686985581505370236720377258826363618195735646633232478303132805150711,1140867475156832075394795391283982752412622794415516929476793581128622824319348646963734788092,28272438079887217895698971360639923260353304468592284055344224466891618301,231611126074025770993189629849502819189202136715099577581501966604325960464383]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 728775639174849112472769698485958443198389773908498919111867316764323887492010601335503435924614331171144240064423600873863660397643029696871307752992109410978400288228441063119087582940223700407119802945751188072383351670421400990699186295076005532419055791272149515875694975831408622391708532085131668536373852230733380994636849060913200288096581240856573135924831551760323501849082323414679047475564691217653848618475516665617439454545571563635946563700058242483400912745004441316051238561839974037479595720381840655566520143005616860128667423822594602900576177849908517142330681566926790801613639465517226931392844882835611073883019627392367797275571705008089026191510657881556845593965011953852735233663956591133961879961740714204866479432993419100452467820117359634986328262360190554739588452693939821542770038003508795152113895290553788301940365594235874582031953989978935545906053263638857598542305224861847307095172190870323718863465001041630050535883230002643238567257770949208669343608504569442555743006035223785527657110823039992512748696372557486036005715055419457425075027971388325010597312135862994116479581420689232560150814383805819523665972849797972378017487321545567676513556378192735835767956982272629300099458387479711940344537549813284159125418146881167787541397188478027204670973597416698939358844394632604135563536888680446455209390219019721421351076439744226616680441890792296847479242869683620038392863705501634694767076022593676295953696574532322411333924562976852791768516953208345170171961592246732768903657358569508036841732724216933970255325661424182501638956774043661518759548141188807762060226615272900352589682292556875406291971656208686883327364486161669156512633768034702248253379111891800654468516781672672700359990025612846335066604348640442604522992422651374712916062539300138528460283309948525301669253476762993520517836327494153221416753053368606207759847929940449776400077078112209521686916034419432460061170603391347060212195840402856513971808240623168738653615294053930422346825048511365075842483917575185583735101543997241659422897823714845709537111278045120122883803733963615016755478883604145021362292627761981147987455968902957548443231244669099726690401599261577282611838796061739395398697040415039169798943165207118063563500437717980333303231493603269993025977206019136251374452927343704955993643109952268644646185524588671948293151100857268785714172409518583160177979809490481366988695868203457563324967546078516949365534804250386267328606934989317139267458912659450084443130351154967410125981554788763599881769511946544945366837546681057586507876074383395188695874969900577312776816805551045669801097552624332791265964498984296191302089846263215940921692908724741825817091156679691576070356380734104037897355550687069611544771565513151342867642006088789132719893967585816529422369360167876393634464295978442356317991990448122806427632976674702567988120715828162177679880)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28272734691963934294847305252560671549037996741106216805389793150670649344,231612230515225620054830915769652178125266809032568842101681342492723056130049,421295371660634732424521181996388209297687695853109602290980796418,421291956132566153776024027067474701540385253147377843660496222220,81091670744159159619976816494625863696,6277679483068732554078890713326157020997743814697750018066,631625222361430574600788342190643834664979,696981371668339543485387276937086462900245,249917580774117165003100735619352639510,83083646369913287366921568327295612955,23042055352555133149195526585759773,10348787271748412348677206288112620597795895339,51428246055913449841453391066797831035751208543525510109214838,43403303839773762381800607218426710179116822181197926058906962698819254393,28272653759460555100817328696760619417398693496419395402483934013898537082,37487134912991731497083,85080734083962072817891212690069272700,231611125993140993674645764575187879693081993576881466905136829927311599908990,2905332102320078307810357495304978839778036766164978827787915145665927521137113216,51427240738838641818362316632103845802675334048190186998642821,421300191690042981101186250405917953452118839168161956293279398152,3451223704637981931733189409588799011966824043449619810917661430167817,170161792854836449776804578178815146252,6277862087835054266420891977853402487386957170575781312782,3451291181573521016624525885166040511805431962795292764543256131189060,127326466636040315113876472610329096679445830152748289537454008867732298123395928972769626,421300192670926938626181581752533652260734837965289558308987779566,231611678348534885846646266965794025596394768671362606563629511838256673503733,1043088755103520521060060906334767753439108616909897284890688804754939890883052839494954564095]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 6629313912549885622403362695974600199075654705673016314854408531210720945224109178192418686036804905680597192106967473316581150282606806315170406011280706825976336321002362546234337207253160647690647005317919028714432496467923077002454126345655818392894580412087606691956245931533839013297942367976501418440604216997121675290316406701373018920908250278133152527480736037628993389297742442875366029952971032083927642267010219998050305718424562398675703951657338552523046955687076178698054789971169753177475303923534965484876663583320745201358549865510351400029083315272100859368858488442985087037041435095461787408277937735748857444612160258820290578895025568020688758948825961796333218818921996222229982828790976255240967682351968528367993733804456555019966186973555296430081548069320352804140532753337294325909457730628981843705232741499363610156365897448465263078913670973018845807146219133245974457272892477254292084155601440822215475062431876443812691620211005889274564409737374041360655620562508816722674287374204605911346565288269479656993156618786511914196275884939741364226199491265366148887145549024129416280222436361431569089665487457156342002127960152303791843727822540386131076239076263258227759970852206947272639539665402647296161067296164214278568789494986575975487337828417848471135152537803344083906543327761273632051894775341983796109826629470140850854588479078210146948203186471769310450555563592210219473041861480840780317018408342714642014424114813010712434511230591159176361124521480156509355424384091695205196399000615160582632824214389088321480100140825777434559798564860960059792543422270151581083104837402175758325466182159525750913741466082544036413934091540678697293065716063767401302124682862683845600253943926100638510297010802132525502335879365733123298325809217665996032412188019220587957226867709792543337275273822834031707984712733820105466062282374592360899709573844568956739333607559468074170216588307434702810454798318670911393005463171427254461086825463838112527615704879119381804428185054785369362838272115062177810851118173255864144508675881794452971025818733677674319538533133299546117361691292326510023987855567761760303975515583613923315362057936498486917111839778945619278947399848771796995226141215483971602259273211266583763042375742281786441754465054286258068888438908943419241564600204362637677399549095077888574038257174546414521428855366846947498778998316061797369680235987414141165198199317508162990045141422318749206801313567984118855175829058405380164388850973934101357785049415711509454556434958097170556504813310432072878299384819941565978063173053572920898457976053404205406995427996023434830138458528220897562543198006597067219519578568167513692521287166191506713547011311067179656429379583024514160815760531715515770077017176072867936321419196380645169615899155937199648197814784574451320653751288429979693502710492)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [421300193063293689035002825849997107759497268849957878841490717272,51428246223550610958820284924622166063320484907477572256709376,6277862067372247295099291956512897510436985832647429110555,51428246055913449841453391066797850844002533960770802131319581,421291956573939836053050991528959925753159419108096445036467501854,421300191690042981101186179619207994114068758206904660025859291938,3451291181372653761092152100723295250262786637480016615692471804672833,265995560126506518563175234,83085512767594247349213178063123266377,3763492480381408793662777604939,12550178777523235413540209000166651460567193452824586753053133162692634104609675063641791122258765,28272154980699751883638553586736671977004530105171395694062463553320041294,33059411727627567545168,10170152610498558192073059862872518407675493204,11329638878428395308374366459787392748499680086,421299187353765319232264036679610240265106344048423008645506055002,307092838319819180569770843,421299188334577431894083808509154083292204788766621594359264361310,421291956132566153776024097850195191890481449730946911980735085407,51426750325299057082954375051297240460957715547110676735212384,2109704938332592719011907386209,83315585074506384991536776012929838421073307089766,26566248156187234843495,421292357867077218523592912557997786811208291330626756264349055848,3451251679621649786593198728211145309759556263514886817918342830930793,1267801728500530117955602398058,83085918386056411904274192475328789363,20609394396236692006453709097974645,344690663530316422297169284651821807992124874558866614720990689119230055070621,696981373615975814883241521659121436212126,28272842526811477828461436731655907958656361759707711471875450676743945120,15543159560588317939004576971985347318604532498583440921128781265089064570957048232871,30911461941902279584766583756176305,421287938664849875623562251311921191317766277190577228688072293324,3451190793542450181108221962747258399275220585421916595104701886675962,231605493601892367430767030992046711353537192054958158564850463898260407761915,421291755265310620671488836432835319700508782886528902711290575871]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 124763122103278428358432316261757843220993432877574716579413675341788479004739626315167381600095281987203722995453974162588345952442048787354146928836059108939832552584861747860145641020443308014359162939550678495406971340321097903169965004243347803475081004576237982963993935484811656810175013054005940333173029943825146371010019690552826154910793138226760647391034786387774422894646346184316628622203504099849114956856792989804095615356844618659909384149755572030139401924562054020266990728240710491962707434466368084408499642834741365747675142278540745560457342674166318421039734730674768134870269917240949380845806226765176905048119599574624925358986230585972025507112543732093323695314248984747323549386670012276932236343276687379762398014593133244224017918399966156181458065372542827813469378050427920224347235724713629102180396936286770905705737801833934581123871222488127076218045561465102463000408912879052209197751932126228358734922390302360700437977113213596544611160402648514379893616362599304158148060891221644289750813392204272056285754812781407454254246761244253487875339672658623567185223110969336441283134486123009089050966355499899494010449332949890057574480916176755418746809783645306619696050198865111937934313546720295950479508103163645377964779996009496375883202439786620468205293867723939085598103686673467984570356571768279535170623309234155888478701409774805720941159552684329284748345257680315373608255390449617306939660981480917818214879625373830639930525819705174377711467531492999831485547168941838110825571172988670162590875497428841316957824331941368206068814894507549235250057307856812065750147499007928306765525909777633631032425056411567625538540373800455327397362321019130259658571234885759170396400324897501240666326464639357656976262905429945454583885223167312361643795375279384563933608439067953869671899841770720219822022513600812757330380914312879734886953750344454984269692515124729063269807691990329938144846541950981104529967361008613004806178366950860353685023962344563662852313177825657456090609375210265879123841613635409063969190958551619084925723994057003809651959942096956122512964540302167899177913639428647524124986668675055272646091053802768150175191819704649168359984243120968527768747844289817932281461681531285233823771174070314172823555916935443122806347709578370390852799628530088163985278050479046245924972350190262019004954064631225594849233481962164231546836522165761803411957983682775624341606932857522436639774938940074097624939869493268866064519992285892087331833791060782306496859957324226154404950763096461106847875561617490766435348659995519344827739893567503067965156540461877499454436668231424680524347094553270492588312724417073249513317146101571454541542355334782419555976435636956999619260488161422296117593762338770889534702924228738054241286745792866126218019013195934271094820675039800739319811187097225488389752252061903060637749754090373420584013)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [28272909954654535713513528281854846149145102883191066339657501810170444983,46051902816580184039945799334985705649858571219811980811457741460075363514,28272249348741413289159524925885748925193133935885657345488593381311298872,354654797646493934058881530188596049777592378682248395692354717412352903134523,380875690662090998762222581433724397804056102372401150659150132730697169681751,1531978380670169577188985034156462706207383681155895377479133879902781596266416215909987040604,15543233679285563844061743460648030634211493354659441501205702359585493176866785115551,6277679483068732554071579148052948583927247946496691060131,3451258266662247092564480912199080373310233866742471844192868910415268,3451190793542450181112972289116174852288099472149217121203773235969445,299847992139132936864185766,214005550966275606895312295,36602538098514862849448,281713662087026933195390377,37192905946661630950826,11419250263867722751982895178385908985516047787,299848877636891670451109292,2495990593821332564853233466797,1393946128717591859565698245341520990748079,2495973667679122206547114376624,285340734711847585269071287,24340129601038615233457583826255334,244598073632908735681585291360986250727,15543204033796842067050539562418034859274640863537397652438150999663306098496727072234,6277865060527600548788467382885003840669200662947473309171,3624840776063483376188650929652,3451278006288422577377295198636810349529420266038899030828762105036277,28272249348741413289159524925885803383000724289607934521067808363895504377,24340010744287881575528233089515002,383169562317026993671028502625498708120253322778263039]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 61892129421626794362075136449299784539142393598939012526808277432463339169113982910111017561529420652741942078841533807288824330563142881269744830504134464853833792374640161291957905016104198653672651041218021120585042979625749547280034351445500735341386181639746594205631398665887380627349677560431159993150772238096538794076969528588703515904182806084273822479323857556650854120479166322564637631701070722566725359749367771033350318097206776182074565743427148036565531019341870602217856721947025487477156843903492664313022445273449687982515897578080239530532952894341673954261442070376604991230941206707000878403511747677339728424010319411441729906641746131682077850388139575394728126687863294113133528947838160102942730439946888279351254906441597452801310773168676381842902736927890117057784124156735062182713602905187110098997598159200192399299878408150748095139650768423738168544957783609181331515334817177217739536480261155821316978033940426409486109433745304629152859522747418525248940454453578735831940819881878124428670351883783641257942979267008883395904187563953123338240552872832238667775802039293010331796248106405602634062402766878180484649819203150804887432684181524772296242340058400365298722411199939401920033377380870338451672116711240650041293325602028552738882590093593261953535989844846192175605820550102676086520558374772691337920038022018343182528773949367354936645852132550315459479384529543162036944022990711880181844623086930829002534912669215904964995081273160842957728335171710094959049154083026271418415222046393007263889857573498414212428821363405498750979305245510790988651054724083254649100285505700305312857049879451152242842225841366106486155049287809780029876133455803019562012649519960515612352496878357940524812016727254055667943841348609302716231162680073867359033743050533031304315514794797092048786999576748937172153924701027557228283342352193779396294371975609617229227193823903411435089810537027451408581273436411109271260449281287573789252135615264726731037614889280954748872051270054732082769531536494766511167542305276024872905019719015849387704728750295256050996096539934814476634564933927004433268856062678712523020096358935607463218860160397517105965705680835527453756099558079774145372467667676221091235032014413815378563597148679432028208680453995810080876919350063918558679805542574452545141112312776122238781868941361017841710279972877312234937062322286950178578590209295454305609317600433994603671580070149125485892503754511869902846484101873907006752979736871381840769544495035795974614098586740644655705337073889329457983727870935065951769152844515755577933044071740927175157958652542931579825008249509939489864531148614769182329455517352497516822124552445920919631685322311350272245544872968359927444047690938258029862336455062514933450758426432041422498972128505322263867747107031204532245788665037067377279675071639345498508492849772561156309179991477676987591080862015026299800420934912249578212)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [33832327020623619624602995055181315,6277847101595481026653409550780210495698864555898189037061,252571818975337407740027598600206728715,421287938664849875624142125136251813023449639644842888016050437644,51428123564025600253743520698923207763258241164321052488023629,372367600248352166950616765,1897312203586702273992843517809023523874279961719799726099784529273248878149549782,1897358344135608800834630622778143279393109471896285960735945958211128131970842457,1241469715433035950869365538338574590852956,46493614582774780122341623710171435278815442184127370697013404223270731613,28272842526813486304857331238666561534091640977435712396936013701006147424,3451202313078785801899356070054417363866435584223848412871337060515681,231605493601892367430767030983277612321123803446944965704960653231029205385064,3451248387206341749823821734126533382106284578305212621238552635555691,1531978380670169577188985034156462706207383680790163052741498741699762816093126418110083121009,284985366762438524427077859473404634904639590485916564886958331202214734643065,6277679483068732554075567643336708029499500057967970926458,421294166408064674394834745079254059254384521451759623550310203259,6277679483068732554071578985674850062829211780928752238460,421294166408073653860894506146783502693996730294632389599854247805,421294166408064666721728130748997631926491080370484121963334647678,421293964805121477513868454516102119467919332449656939528768634751,421292759601588283271161798044532863595967440797411602434142158720,3451215477115195325702978054907176180577857005807170356642992779870082,3451223708253715142933635313822880951174525092928420566752415877873539,766318296273038641854440794127998649241624656049258372,17971584578861518232449636572063876770546415155651674235539389346555918497072557244293,51427510547856898759064374380464143542565800347147666635800454,301051014280030657893318535,3050435381234500951667375226760,2228535091959916952034807562121,33797732176027418017674,421299188236497717278666927020066972285417973446839688600197447563,51426750325299057082954375049187859944148156593442761782902668,421294366539632542261437410793333216747588216496592533669421170573,3451202313078785801899356070054412710594864965482070220070560438599566,3451282942802094540995421663544358021580935238425012323860935644987280,43292821978331779059922061790600103732616257163360399864789361226804936593,2971192717808579287289579323282,2971207226689284079517284024211,10142403264407387631141205342044052,10142324021735401825755874890530709,85080734143377150074437397927974027158,83086648750900361437859911517564878743,5621570168039573247063696207883997271711251369605954616834455751278488,6277853103252177744349258206166376436148517796585250144153,6277841129169263092261649363376541991641737755529925541786,766338026768160952059943302451532933132687838253334427,6277853097406171195025646533351637105283385717961519972252,6277847121325976148963613998484356128402118344853351743389,6277679484164948001394074660694443026633674571744703070110,6277679484164948001394074660694443026633674571744703070111,766318296406854004076425060140148390221329037140082592,51427486015957084993465214843905326672839788233319968238649249,51427878370725372418033561716929183103367553041793003683757986,51427878382697993831048318422853769252979343538814403075817379,51427535067788475616560769919852985317178170813012933438521252,51428172633825422980022204718832828129078434479593015317807013,51427535067787014114923439016934781632345454529993277505978278,51427853823858320473742497219401423243458450410977065182347175,421299389520678840100272970630200294302111523903560692627300859816,421299389520726730585925029657023992646709971065548778224869097385,2268180606174235228270086078378,1897351107019765286701962727531600780632973645713184421586559808169954557622665132,10142353746805225920159437116424110,41524357213085574195388599489331976953050643724164693706056408848535437232,154208947297157164233390511429343723442,51426750325299057082954375049187859944143139331269489278762931,6277679483068732554071578985496564934587713465717818769332,6277679483068732554071578985496564934588398012862252892085,31585842473707162341482551047653049411819717513172970955722844344800460726,6277679483068732554071578985496564934587389188952461721528,51426750325299057082954375049187859944140777823729292423970745,6277679483068732554071578985496564934587389188952461983674,51426750325299057082954375049187859944148156521367575559192507,31585842473707162341482551047653049411819717196260320898665493970624659388,31364986590609864300284638860060184597341282006278240540822192140323274688,38874086615917997701013653238217599179309417799603757875370419638239805377,4745371901357177453737018217555859274818044164990693136049600197476290,31364986590609864300284638860060184597341282055827276397480951304357199811,3828733714674055700718339704597190502605136969705478057836781289521092,28272154980699751883638553586825880410293027389811016167195028426738024389,28272154980699751883638553586825880410293027389765075214946057664752172998,4233132914681315297638344930902484962709694093727493609700180917600199,231605493601892367430767030983277612321124468710514805148731825976105545678792,3451190793542450181108221873391831104772068340136368954114354235490249,34677824837069334918253321673953156814517813996007376325462835958171647946,516739857749183996293743277698057246424523204357763359041876049867,4233132914681315297638344930902484962709753576504891274258627488038861,31585842473707162341482551047653049411819717513198362382755763639131094990,1897312203586702273992843517809023523651272503085351421999044788659177663784173519,28272154980699751883638553586825880410293027389811015872047103452954378192,3828733714674055700718339704597190502605136955194678873620097782300625,231605493601892367430767030983277612321124468061319237878743714872468876083154,1897343869461603366435868478689311310817158303445943512819860634022615993417646035,421287938664849875623562240404276257906746621780861336983530422228,28272154980699751883638553586736671978999264742749983507701753860244258773,3451190793542450181108221873380941403442995192329357912339820946833366,3451284598953621737459320863398204413462833595754350839535936228736985,421296777829506159504051216839799000922119637284467331897555337179,51427534977982488069023118111663069232390051506456087661297628,3451284598953474695710533138105590602201683283838262770792209669079005,1897312203586702273992843517815010200134646197840456124936128422918831313358077943,487647028240223364017480879861395110743097410982939780463654359074071489692324413354850974920306008782097732438966271]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 33637768063581899038201760523968891688127609898364656179888717319931001666579800155084170420199185566263791754183683277712242711255742420122813904671208093835201261333355392065067745784799844638717690016168999963191135493444459032046889574429877458989346611859412111604579299479457206666527366884787978595123604779686234661023900625605535756561222385386686320484845039257882940844164792226850151295290761449125898394955344267686917090427680899989146223884924736392807231536211568927744503089093098009332291235415865733793277949996045203563350837311352121956356916881490129340230198095769709460039112876076706817519869620250120926376970680866610321579142775008513775233484043971325498789673328025332190737081310155451005503881485986958584475429957226155121926038280461610508054302365075155198117831266909894332022489690734390902062006340024804236849042203766234867123345214597103493037488318964075256653969477730251012268531317343158193816956579878663511180470021415473229632148268377094600463968284213051371482229891391693563187189908433629831283221896381344478501821140122264513140401352568476189858937477898257709992516111368507309654266083074901619295120331938228421880006869486641904523210051948364466144064732079712787447333179809875466938212950835481030878351989059796559021924365360597256359128557452279068540010450725643293222239816480960099352449761149753968175838476563488731700723229545202194638981597157501925647605738418289870726167337138694239489808281706180251167018703967117870117849998586287334794711929264694766426661209757211746967889138881219170685644860372935094736437757683382010116832631347614368324369075185295000811346310946612382857489268170941856891623676251728914927009192729240247430146658096465310933313905847693491361337796273711154763852271841854484261344641233335636392932302161871002773024446018458946180683881119700328567034196889468095758121150581093852809399747327262693920947930323552808988695883754896465548537612140068045061481583471282865479957748887569212579653272170253794064745366474393255644446117336177847050076978788836564425295029769379040125690857172394623322411860181250226729513029861582980346247799380109214149667653205357685142575897982149250347254564322331826996486481886919836994642720134159306179054484342897441306288009146548216824579504435911507571020003414557891354494349440543208118076574945996362154488749744272174638133817450453295207144628329344198468108178397363364527712137388993733394509471441540511173165383074766785685877569900111657489270759911155594258151335657391455058339349635606862101752196222714909610635060920412836829144027491141606490780078568804631010735226897426876675720530822199778475016469607750405694021469803331060127784195496250591730236324577387266958577200512361838717496510228030447976190471085526509905797320948203595511743016413440722377220313486465002775693893602075066007888005688415624207849117936257071863849003184725596316027865777554743800695894138622052496240540977342971459737798221162294471665655196097296056711093398016409983684473354771606451608456377512975812243796355537766285391166489004905434724135582807792208207644573630158534923945469852385919112965602102097629449783069659565411509287223931451644344673800133225757584313943323855445527711066384177902494280604191112)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2535604677586573466521560891454,127329866684586897358480684920476349816624056931063901685088676974479280478899164635119740,76562320309736558126703525492673863689795337037354429188672553710457590610412437370063989839126904981,28272936903083474333820356769951340401672223959379976463003458384392274146,3451190793542450181112606913674156407951459508040116992685374650106302,231605493601892367431061306055218702695943015376133160058821275097573652087282,32394446078816633348833097584063324736899271741279038647439450879486003776910565747676243058093815134588258618833322717135358,4050654669629682260024977080831]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 5450079604820951006364540822036805875823992660038660449452880239783271606610430263405037991990325496160303535671162316462592300651968248975813886199665972345944864988441165348717900050819168370695786790693122290916111164277237361847888974447105806452088122167930749854738046158788091172108949907286386025929577101194487874737276427494734768780518145733639830616842498718571734104922550982130334320640547401488548084937173144604325882142336869372690773136501365346458957181515405068001628575413171826740258187672119614591345735945389228425246984580107104450932975671531921919284198858314464509003463842871053782393668870858656705085965038156211972412877430578435091688565994154271712221134899666953426436440931429012983161967666409743349848754097668476095962805617169205690755762919405172431466344292038119130777478640235411117331591995941597717345273348096442281172714419921790853301537555970641898914028709487952105790580119513632775373672196467426843361750503134864821253341883401353081253046134565989719241075576070067320339254198959864727512614063936013463416483182717989698642279347975920840390468548094105591173322004400409144270439496844195429298556820652238522991885156636800984870146881439825751448426226791816552061870977814655320832195017213434041890533777202501231598534003055599859597756233251829792342737138873540658829803881724005067485241501095770642286031033678169932192398834533953567138809802529612840279428359952615929836803356837318285075663595113937172120549640015567827334894362603099493759680884832169045478014538092263223415758649524477089856028264665747210424885228529395619666895924700782546053431042014735958288470854684878119328158971531325376043191587003878219453802621920338870708336934670586779900020029247835445750418751370443029179893383725282639082085852838161621623032730288059634340845995259088648138517649531948934490524839677033192239921006854617764356321422169785177559250335235710079427588757723264187811369042476657258664497098484404920642242774653560336645159721132132880682364631244612810381949022372112312239071176616537082919070160160841048494099714370461249116837797230287388794352569597215667094786978361034309916445078824073162116208982093005328012269437307466633941012975609944578655427323354748867900020463011383108621313832559786252178027407664995236488648443201070687490027284753804801551733960616978793139607333236893398405351116862890345343208848285056668457379494173220824814553190564605115764761439057217099691439146281207424898645080712358882422715814380775884777233058641728901753472926956663034317172303754578796789643208988229075720223912685939276695968405879642025442776706093591562666913396746820927273699450161779084639030069627521515690952220528540065077406236986485908014082782063631582132)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [421298585536729229408136782173220079158694168263294690127648834103,28272869511444530209144181062539071312989271533413486346074940265125036665,31364986590609864300284638860060184597341282006309674825741454746137182842,1897312203586702273992843517809023523517402702330880884705724051804082627288384123,11749020676174787373755174384697996667338295139467521678484691241961779671556354448852191335826045,2816295215745131765068677122442273196603847152201297381900404000223773775781577346,3451190793542450181112607270551432410272701101648423876671809398948487,20122368940255492403050321078567561,231610021700238950627333557383889664405363053194997844809151338722516215448202,421289344858244232916870954541227453410004653093741999454392599179,28272154980699751883638553586736671978999264742749983507701753860244423314,421299389152793107690999845768077510890307345452860325250626142877,3451281303524495701078928344282313630434343148132954838538374907609759,421294165672377009887652962603553803179079389138184998893250331296,4233132925729136957549579848217904739363288468803167055982944391709346,1897362866711671805172829178885032075715332290819725771693221866579036064398754492,231612009403185179599379451002812809220924977094604039248185416844282193429211,6277847108903212231650939193753035050313712677777925128928,1897360154049772982788667052563144289635224899258272827511906079081252870698222307,421298986486509786858479588489830826666886955747166347271756235492,51426750325299057082954375049187859944148009145599760987505553,51426750325299057082954375051297418725534070645976850513183635,8544958618972146468688578832860212793528739836558304331345986551706600944769265806950257520231324,127329805864990134620756187123345873654838442586770480261753914161450530422695296108512201,3793132685026031311651672346711992952726198037271729801997896088113358562089268458930968842204973166643190832722952602623]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1760662716969563941255633156930055416252559529591874396249993669198001926831128953594289467800044337825629153723293983900828545622095678154211359342397390981867594985465605468517691937536351688837225106812184062449733651259651565989215203216854728920545386622494143113025083763111537480125073924935696735237695079245215840368760507576063015902852993740828719980418887755678813483457558467636163055148714659038017559688358551113537642294113084619956151000255610104981024634155778043580409872128241301618013598912043394944401160102562221941799085554816421970898482245699306423530164129196216087111988995076971178489465967068807043512737930039786817786540107646687060289829872688998494340499808745501228416178489864755478739588150580086214699331440123679505942052955774434938583905845055197726760970043769794857083025112775764218734033571168941717686457445420637849029868175146008343341752580929712479822993479780636121412245261282703606849670358976316885832070327791682056324603833734413849322121109946775434504070993028549829183656181056308638220299201150678267353867309159285329480164552680053619485901561436042657284520268466027305531006042116683546623724342706093588815710542978302455046170046180924862388909842743081185683278123451084808846843491651342815719900276397452542906129694648148797231438044210502349201663729549405383274419012236477849969317481578372446967657228195155122481409639824067442272057001886485086727949387199395660093593822556551573458281606122332611036019301581723711730913144601826917131437319673741059836281403315738701277148968382942658457285914189312772621038246127836888441078985528414304393552550869342043411622019391417806183618793736835830650596155450640021250588115479704705329898687333028448466782149104368990553837888154257220538022418794443105104493353790975070533281687917371056595739403340609989937736105806017853451553332306844651415015546705705350581531197106529044433887444444598534389138411913353354716922085942306396031361882302812976742147125094610487597930630006611130897954476710626351320614933592049015047488453769001431840590084620426903649458890124757695275706885389067017334536008218534951476124793534857686545183796230910838330950492380301762006643210145932681162986408950310116650097261368127521777889454595998898920720083279316468891244735031694681830580533071327798445050006895233608682995316870417325342748337736486875013286897911326243092321396194171375912410650847101377143685379169121375632030005693867828680641441379120335454641856961631325814252108808664553579416741573055606981293285484794091962126865975129340133547113099724342318766967193232400452111827181167011997878886352546897100429802355067021941776775782816896224502126135065555561618892048819786325708488939307598797090822251795196977980520969182750619744638067210372309186676091513470905168334798406107068924592676248138012145698774993966907131896413479439101209763967622089087935358293131853553)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [766318296273038641854440794127998649241648848257860822,5122811161728523149752671467135058546459120382930139626104854112290035,83767923236482936845178845642268617029655745010334406118655289,766329988509155632093893182184952993576079730624349673,2416735833020287056196898964972,28272572899366608287706572486320038823628025397702357213059102792878048754,421287938664849875623562240404276257906757507426873062542489339383,1897361961975546697091403411637755601499931177225759910488837656953524363962795519]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 8054392300965900877417834890022323374143399159189293598545274727340457181130350646495227029276722887656097594239866773344372168879629158223106891227680125679358151554023871527719262568680354672268238464049298448616742659214890493998933699089232592166149246420184288404404408191990833256039718386179440793142097448322640711442107674724376167466772886799604703012023804981172095661102172866836620068492164999789822492847399501643149145570252514113858390549631367473052528172403496150874798772599257677950415175898041700898257761730463011670056021072525256550952306987925682044059623292327492294625601950086247113866392101585748447262229277974959626015488853010608137018989962988519866743422647807932558804784008725933868163217777366870007066144042625307012928689052764683069112998030335178724104139104386425839557684087570514498184337338010044950212921738105244858649202076883111622688940713657270111374843759006591189393215797052768199257945657082583394097141897347004513345373455784045954655192666101887917914569162510723157724293404653821156508574685541166680968242975511514174172069540381684412742549966061540341878823325527625675202044571318045503591204475019352276767043074281542309092143675569111514834609845329575151673009971574779208864380657654494572371439560611657064293447781907777111204078404458089598015073265971029739468907662402596341123506097748596785906205257495075063467621248686518411401780977036541959754907342775971433431780127527878612920345819096626458628595796412578539000410555923022251957569251055687519811953314154143377315300903302707697705865428920811665629321006708588032639397501703505432651639315957988722870937815087108190170630961891982109110980452736607840921370385571883267663749191271519805262412143298664976658739630861100721247550593249517927340313269455786180748301847677277987388152740651325712024274695654407608433128585362760187877221999418148262846215742612734468037047388455607591734859334710667454930085102848438881123051015283755113361758903985799155927191378308463643073523700287405224848096633983715574237144933467090194336409891971260582661096741207221406003546523848406681758443264539167856489727579608083105354693317902274018783409298506348770047936969897983977605869004575024626041618358263451038351792913504921679812809694854754222033679380518877998573823441187546493928509543262491022389742832872975797775989054128274507005373090694296444408238787858276856723403454087281170298175818574887372496291497752656068637995262419283418604652025539907642529615968316805659779175917002038895161095982082151140065831792746422357769125512899564327218151195077908671411852844115452276537811880747117612138710478844053718653783069911442693461814949735952345370530765328968130177441967303365611508889308952075424014758018995900618372188537172476372705626555404)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [93544713900517412335747167251952960112503009756933]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 262 s27 17920 (Replay.Compact.unpack 262 17920 19562629564749778980984162240646876948633500297049680372301703786971849758397000556884512572528644771208342824599411303847852794476536953657161065645182924022190542877022570962783043494713599445349073813341880407960459326895593181673885358028620392092083009606731533955991900729876224524645695723759727231705372616813359416715974580294442613395816707060201691951918063014886170096563999966495300656422923182435195009058983493123612703439362149016452339847138907185722678486879506778313712284564925778469184171213397526063067396876821224699837479388106092754735336336632099381232805267884288959536936669892454362348749273545284499652445024797028657140315831659710075586826550599095948444322012797218955687101523681373911888499045998965837767718835012638947743982478563782137450138820245428302791574892353862921561350623950264457178438205403554499234837434608293886017049011821196236210782368744445061456434899983752309662714340854176635878469679370148872977409346418657471567230238635508971322666798154523757907541258452284488101007964010708838562018837393299578807867917519024138638293992838822585422990008030299026609784370808218582466264149580012391066269349056228324960118814218419785369252262607464568523527705032225776254334957150412107308770802368039466215424628853358993178740924581644028817443051695742941536437362383680779982750577802531233710860914724266691750464799560175459963460014766472632974485551203104)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847391101043935655046101681314754756484590543778611200 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))) 18181
  rw [show get s28 18181 = 115792089237316195436627847391101043935655046101681314754756484590543778611200 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have bit10 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436627847391101043935655046101681314754756484590543778611200 : Nat).testBit i → i=29 ∨ i=41 ∨ i=113 ∨ i=125 ∨ i=126 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847391101043935655046101681314754756484590543778611200 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847391101043935655046101681314754756484590543778611200 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847391101043935655046101681314754756484590543778611200 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=113 ∨ i.val=125 ∨ i.val=126 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
