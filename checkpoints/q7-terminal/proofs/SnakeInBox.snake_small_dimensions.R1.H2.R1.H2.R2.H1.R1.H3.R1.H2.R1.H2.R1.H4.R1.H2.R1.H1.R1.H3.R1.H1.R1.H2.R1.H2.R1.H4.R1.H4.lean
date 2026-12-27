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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 20341569134595)) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 1105927) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 22541666230281) (leaf 40134926082057))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 110511187435657) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 15944059559941) (leaf 24740957921293))) (.fork (.fork (leaf 24740957888517) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 81000834017446539126980612) (leaf 95117487743109)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (leaf 1187857)))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 98416291111043)) (.fork (leaf 85222285795459) (leaf 98416425328771)))) (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29139004465171) (leaf 46731190509587))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46732801155093)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29139004465157) (leaf 46731190509573)) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283)))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269))) (.fork (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)) (.fork (leaf 1237015) (leaf 84023517546408279781031942))))) (.fork (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))) (.fork (.fork (.fork (leaf 1253401) (leaf 48929945329673)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 6789122479188201341064)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 17044376608787) (leaf 32437673631771)) (.fork (leaf 50029859676187) (leaf 32437539397651)))) (.fork (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590957989897410068490))) (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 18143888236565) (leaf 18143888236557))))) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 51129237069837)) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559)))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 53328528793629))) (.fork (.fork (leaf 18144022437905) (leaf 53328528793625)) (.fork (leaf 53328528793617) (leaf 18143888220177)))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 53328528744465) (leaf 87046201075363972919787536))) (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (leaf 106113677910161))))) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (.fork (leaf 123708011454609) (leaf 8264866511433774596240)) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 24741763391523) (leaf 29139809902627)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528088969251) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))))) (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 56628003282983) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (.fork (leaf 31338833174565) (leaf 31339370061861)) (.fork (leaf 57728185999397) (leaf 57727112224777))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 32438747504683) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204361715875))) (.fork (.fork (leaf 8633913990596238000266) (leaf 1417261)) (.fork (leaf 26941055131661) (.fork (leaf 59926403964965) (leaf 33538393350181)))))) (.fork (.fork (.fork (.fork (leaf 59926672416805) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (leaf 130304007577765)))) (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524477583) (leaf 131403519221927)) (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 62125695688749)) (.fork (leaf 62125695688745) (leaf 62125695688721))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 62125695672337) (leaf 62125695639569))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 97318524526737)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132504104607889) (leaf 1466419)))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133602945163427)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602945163411) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420)) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)))) (.fork (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 135801968320663))))) (.fork (.fork (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 31339638497305)))) (.fork (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 66524816023593) (leaf 66524279021593))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 136901614297269) (.fork (leaf 106115288719513) (leaf 136902151184567)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136901614297241) (leaf 106115288703129)) (.fork (leaf 136902151184565) (leaf 136901614280857))) (.fork (.fork (leaf 136902151184537) (leaf 33539064422427)) (.fork (leaf 34638576050203) (leaf 94902964506261946789871642)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))))) (.fork (.fork (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 68723570810909)) (.fork (leaf 68723570745373) (leaf 1564735)))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 69823216607263))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 105015642808479)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 1581121) (leaf 7121298999747529801888))) (.fork (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760)) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)))) (.fork (.fork (.fork (leaf 9445602263833815416992) (leaf 1613893)) (.fork (leaf 55530236715013) (leaf 55531042086981))) (.fork (.fork (leaf 46734412128261) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 117111747322053) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (.fork (leaf 5302198343) (leaf 6912811079)) (.fork (leaf 4899528711) (leaf 5839118407))) (.fork (.fork (leaf 6912860231) (leaf 5839052807)) (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 44535120453701) (leaf 57729259987013))) (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 57730333745223) (leaf 48933166964745))))) (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 99135754527527676485861384)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183)))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 74)) (.fork (leaf 202) (leaf 6107537483))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925)))) (.fork (.fork (.fork (leaf 44535388921869) (leaf 59928551710789)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 121510062301387)) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (.fork (leaf 8707854109071898083468) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709085524113) (leaf 8855446076609906966728)) (.fork (leaf 8855378520966094717072) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133604958691475)))) (.fork (.fork (.fork (leaf 1744981) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510599237781) (leaf 9003002018649834406084))))) (.fork (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 48934106587207)) (.fork (leaf 52232775721031) (leaf 52232641372183)))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526963769431) (.fork (leaf 53332287348761) (leaf 66526426882073)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073)))) (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (leaf 103972048106303450790821912))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))))) (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))) (.fork (.fork (leaf 1794139) (leaf 51133398278219)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 138003676356811))) (.fork (.fork (leaf 122610245001371) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)))) (.fork (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690018385) (leaf 53332690018337)))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123709890961569) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))))) (.fork (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 1859683))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606166798563)))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132901) (leaf 128108474179749)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135)))) (.fork (.fork (.fork (leaf 57731273252903) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 1908841))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 136904835916005)) (.fork (leaf 136905372803303) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052579047833768) (leaf 59930564976683)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002))) (.fork (.fork (leaf 130307900137643) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 59930565189677)) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))))) (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 68726792233005)) (.fork (leaf 132507057873125) (leaf 130307900350637))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 9298240007368016167116)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438291503)) (.fork (leaf 9372026984762366017742) (leaf 9372026984762097385646))) (.fork (.fork (leaf 1974385) (leaf 62129856946257)) (.fork (leaf 62129856946225) (leaf 70926084202545)))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507057856689) (leaf 9445818464107210014928))))) (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643))))) (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (.fork (leaf 68727329415221) (leaf 64329148571733)) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576181)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775)))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))))) (.fork (.fork (.fork (.fork (leaf 66528440295513) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 69827243696235) (leaf 69827243696219)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 69826438225983) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 9445881521099734106302) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3227913)) (.fork (leaf 3326221) (leaf 3211535))))) (.fork (.fork (.fork (.fork (leaf 3326223) (leaf 3408145)) (.fork (leaf 3457297) (leaf 3424531))) (.fork (.fork (leaf 3277077) (leaf 3227927)) (.fork (leaf 3408153) (leaf 3424537)))) (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3244315) (leaf 3277083))) (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3359007)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3178785))) (.fork (.fork (leaf 3326245) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3375401)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3506473))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3359023))) (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3375413)))) (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3260743) (leaf 3342663)) (.fork (leaf 3490121) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3490125) (leaf 3178833))))) (.fork (.fork (.fork (.fork (leaf 3375445) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3490133))) (.fork (.fork (leaf 3178841) (leaf 3277145)) (.fork (leaf 3359067) (leaf 3490139)))) (.fork (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3539297)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301))) (.fork (.fork (leaf 3408231) (leaf 3457383)) (.fork (leaf 3359083) (leaf 3457387)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (.fork (leaf 3539313) (leaf 3359091)))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3539321) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))) (.fork (.fork (leaf 3441021) (leaf 3473789)) (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 3473791))) (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195)))) (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9664782352))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))))) (.fork (.fork (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682)))) (.fork (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (leaf 10604339230)))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12482723851) (leaf 12483387450))))) (.fork (.fork (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1138767) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (.fork (leaf 98965710602256) (leaf 102264245534736)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 136349106503696)) (.fork (leaf 86871619387416) (leaf 94568200896536))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 102264782405656) (leaf 10201194520)))) (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 136349643374616) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 98966650126366))))) (.fork (.fork (.fork (.fork (leaf 102265185058846) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 95669054717996)))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 102266124582956)) (.fork (leaf 11543371820) (leaf 13892943916))) (.fork (.fork (leaf 116559775957036) (leaf 123156845821996)) (.fork (leaf 125355869110316) (.fork (leaf 136350985551916) (leaf 98967723868206)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 136351119769646) (leaf 102266661453876)))) (.fork (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (.fork (leaf 125356405981236) (leaf 136351522422836)) (.fork (leaf 12482895930) (.fork (leaf 13893058618) (leaf 116560715481146)))))) (.fork (.fork (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 136351925076026) (leaf 14227767375))) (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271)))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 125359358771296) (.fork (leaf 136354475212896) (leaf 136354743648356)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [9, 3, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 0 [12, 15, 45] (by decide)),(m.upC 13 0 [12, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 21] (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [18, 17, 27] (by decide)),(m.upC 19 0 [17, 23, 27] (by decide))⟩,⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.upC 19 0 [17, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 5] (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 17, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.upC 28 0 [29, 20, 12] (by decide))⟩,⟨(m.upC 28 0 [30, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.sepC 31 (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 49, 1] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [38, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 44] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 2 (by decide))⟩,⟨(m.bitC 5 5 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 1 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 8 2 (by decide))⟩⟩,⟨⟨(m.bitC 9 3 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩,⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 15 0 (by decide))⟩⟩,⟨⟨(m.bitC 17 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 35 4 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 37 4 (by decide)),(m.bitC 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 41 0 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 50 1 (by decide)),(m.bitC 50 3 (by decide))⟩,⟨(m.bitC 52 0 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.bitC 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩,⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩⟩,⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439815,43759407112,39464570889,43759538186,43759800331,81366276542477,46182978195470,81367350284303,151736094461968,81369497767953,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,433245435105303,362878838411288,433247582588953,433251877556250,59379265671197,332092513292318,340888606314527,340889143185441,393665701318690,85771840229411,94567933251620,94568470122533,367281180872742,376077273894951,499224186818600,21208797225,27651248170,19596021803,23356477484,27651444781,23354118190,27649085487,55572729905,57720213554,62015180851,53959954484,57720410165,62015377462,62015639607,57718050872,62013018169,178140481753147,230917039886396,160547220000829,195734815412286,230921334984767,195732665831488,230917037920321,512426380529731,442056560644164,512428528144453,459649820430406,512430675628103,512426378563656,24430153801,398961164933269543421546571,55572861004,58794086477,63089053774,55033827407,58794152016,63089119313,63089512530,63086891091,34536232497912903700565,178141555494998,178141553659991,239714206650456,169343313154137,239718501879898,486040249208923,486039175204956,521223547293789,21745864799,25503961185,29798928483,21206896741,56109797479,59867893865,64162861163,55570829421,195736426352750,208931102888047,208930563919984,477245765030001,490439906529394,204533593116787,204533591281780,208931637792885,490441517404278,486042931925111,490440980271224,552014705430649,490440978436218,244119770468475,230925091967100,525629111111805,543221297156222,512434432610431,543220758188161,239722258862210,244120305373315,521231599505540,31947657349,33021399174,31410196615,31409672328,31408623753,33021464714,31947067531,31946543244,31945494669,33020809358,33020285071,33019236496,26577834129,26576785554,22281818259,3664450022650534889795930886292,66311590037,67385331862,65774129303,65773605016,65772556441,67385397402,66311000219,66310475932,66309427357,67383169182,60941766815,60940718240,56645750945,302267762492004626020765858,274910391472291,266113224183972,266113223659685,266113222611110,274909317206183,274909316681896,274909315633321,257312835670186,257312834621611,257308539654316,556419732115629,547622564827310,547622564303023,547622563254448,556418656276657,538822176313522,538822175264947,538817880297652,279308438048949,266113761120438,266113760596151,279307900653752,279307900129465,547623101763770,547623101239483,547623100190908,560817239724221,543220758712510,543216463745215,279309511921856,274910928015553,274910927491266,274910926442691,279308974526660,279308974002373,279308972953798,270508584964295,270504289997000,379611858025047785011482826,3723878398533908715133967536332,33946116849130403926223,295012731564574974149791953,218841106616742743149580500,27451673835331179581655,295005647204103767823323354,311907879299243541086212321,23909610725211147210978,2416152804,4026765542,6174249191,10469216488,36780085482,38390698220,40538181870,44833149168,3490025714,4026896628,7248122102,11543089400,37853958394,38390829308,41612054782,45907022080,129756600832257,116561923903746,116561923379459,129756063437060,129756062912773,402469848453382,398071264547079,398071264022792,402469311058185,402469310533898,391704363136410020340699403,394124871286943072905269518,33945864629959086248207,191337842970896,200133935993105,186939257491730,472847183614227,468448598135060,226526510551317,235322603573526,222127925072151,508035851194648,516831944216857,503637265715482,508035312226587,1677082984009473337116014682266613420593442,110874169635,26714110299565811962149,379619974628471217820340519,257527913381994995692802345,276870726549865660946780459,111947714860,110337102125,111947911470,110876397872,3733767402735228284338795843889,114094936370,4209126706414113260082641113395,25475964284228668315065503156441398,461828554846805744978694456,461828554846755158853521722,473913975381508598435877179,494455678061052546466844989,3644784427818549221701916823870,2367220645020199975997378335039,2060145022143449308805405741376,113021456705,82956423490,116241895747,102822875460,1911606725867492890238977347910,3050424500902124420003460845897,301056917940763964056211790,24989077512599129068293972283920719,110339068240,3793203039553154290014651683153,85080409585215455019622469322819801432,5709682305685905030576451060872606052309700953,461828554846805749273661789,295010370147117758516138335,85080409585223917500413821525277938016,278084965896596592349352290,19797493857452180194914308276293988,33650536567599694778725,31288614639056880046439,3268312835528038054057002471785,102823137643,30830500685095895032031022117589358,102286266735,113023684976,102284235121,2436495720376259463441191375218,297423793991242605182685555,112486945140,28042366043830084112758,229723062631056051436032375,30550979072081988686202,30551231273664879989118,2535609505025548435034754519423,478750269027835068952154496,484784271504135513069195650,102285480325,3819501137640591751,2198811231504886504404969623948,113022505357,27747218134252147839375,37783417958417406103953,309521760131528172886528402,3783299521305122794240196153747,2535592580064073812629827588503,4119990186111273874514359095706,309521760167585565797781915,105505984926,20771653705709708188292620749050273,470277161668759962972721570,67797605706495997883648211980384342438,301058836672367999631790503,301055294375075096216506794,2139382857244862184151906390444,102283776429,680645826161727554313344698854611398824367,28485214002356463538609,170161387176959206638004697094633230771,2416744297419774144189433156020,20771653687573164220604610439745974,309521760131563359674536375,233350725533615477018628537,3723877189608053071708579172795,102823268796,461828407236833154376339902,3763492480381354750471275680193,10304702164991478401066422056653250,111948763587,28883300220580992939598538756723140,301056475002715806500065734,20771653687573016646671820025696716,10304702166201142054406405964435920,3050424501049752422387882791377,102286004691,3773395998924588214412358717908,37192671763905632932310,2535534550886862543083012657623,19797493857452180357032899745354202,111950074332,3793203041324257920268678074846,102284038623,3773381483992414502928971338208,81345679842,2535534550296548722723844035043,25475964356764217491936660864537061,3525797111177821447951515521510,301050276302176920407773671,114095002088,102820712938,3723878399419406515654096589291,10385831768338971542009828030419437,1881880445346907620353327534574,101211345391,308304126367774272855413232,3050428136091370625695795515891,2436495720376259463441191571956,2466273982050450724810612576757,37634654943360616010232,114094805497,101209903610,309521760131528172617110012,3763492480381408740881655828989,696978715322273227605948756224043687875071]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4555487215899778086612828180469613308711033052997981469376911729527292471331625947100720005646026234115336707290099441512129784522812470548629862258187939931481163768686538980747694452954917577590236167507371036661746981890421546642265854766594212696644835821528372379402869374590965287785471256047073187400902918200831209599283485432992347251428616607941169675935864977991733802879107740254800493596796221606507314264049652430866164804499952413235143726928994776669433255322968316323403330230243259735443008865134351726736828942253577693520536205214394278557027845861113819391028992444968708913216521908555468116017696016417883129584223192670091174346264997853606206818942185273780720662733161800810433792767553349704579155725515383806695054261408247260189978443980871837608142679780209231161135631443015890316556418772763594264811646807603186721113619688534983178488373515227879136406663777649549765889786948930139824783677753925022705422726668805286469532344083679649791812547838475554837793386045349440073918558757275472457251846874275158166849544733168032246999040040099968708054270750949455885427993964831545395703288758415653548611806566448810217165031610253945068331937188278267954411134292136060389770323879768286977009301606344968312843348578965934418326699582804728680050542213583801332756388711313453918032579264100753289431041650830324861693316999028755920198048100163868054869585566722381164131887678086037738390857413698531906205464640815865081954172255811287255898952174830838726418521953675317351275811070264561897375312742143227123831935327843395537615959375090791335449793565894652392010881060248818348796511620469544537012706635059119931983381143678491195973310749434636476944205082178132184005071892740851282638372449730577001214887455716023079565673423598803310786415709782594175117175561218470845517026878893198424284400597902793296723171903576216235035913501227684393501102935213501733480397618411741186895168930144864690217512387022263545922201624115813878740746768314595285048825200602996680680513547087446301107628774869345713031423903951206610852291906663425500735610177091325045825971909980161376516412597758882860801243541708534993717874949244183388095024424905218233650703460887897924912117622227133042820149543915637736952937126762087578968174958832817505485824856660335132687810270466384134212978676260852887316765943400123299235431971599958000834592455905379412140308991134424636413684321383729367042797274565400920773894254003388100336884899207114325286908490034134379631046631516731743633577416313001179263668026377352385337857239454276525011359327903068281464942704850848366590068830709959641729021555822175546159454849873662633882933981976298692841077625043009549852272766151472800961127249464892954600152681369475858164438154881554676622738496657010807755073769033104584300967306246179814806315996199709478213290600101318597858232718142953451845342772498538362678414778530088417013839624747098013999614800021747550129610351035384079228227656990648405978930896593197326836181669784471677340677992041542811986745067071027484489412697465827172693865992765948906874770620898387633916110457986384175785238371886039745281985559678318438913590071444865794787739976860310229904837934776415640713173780645740684100480798514974182152621944715195128634310895629197389891967644515375952149289451741993853841892751929007842558399252831104191529690516446711094594920378657954020745095719684842212234400985613610952023443350968918477698966436781730623954498079456993450118809097727887073777254164764495628277182340484054327968245609741682077418674999035451014678772103890596845026993253385877051412576305108174585024010706792469876132806686530145660441337037819606563686276941394738809051268260010018087384441259892395555977468338366009611284761972002845704560737066818479194565608728097179771319546295452936670751794011440379357754382062742823297558456206752275760956490578011681897030962974418820953299337706028343986742091463847704147475003234096572886362831963680647935331803945523859514279191080340843882486877581664402286990707511967977671737669927337795313131037710297400564185453354333983216577912021334377136546063176171277937733231901070856515789153485095262004141889738761267478394383628206835737980805874446995477198508558684917775644822518260071192972748439439802370)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [691534197451538212190534726467527252087297,24339961175909654795021939850646020,23204007592449161808782309384983046,101212262919,30506001937269466253650626960069129,29856974740725743986936139547644426,3793203039553154298817187156491,309521759789234812412006927,30830530399284500837764638853992976,3109780340941191454815375233553,28558900509164714133691707377095186,301058836456195225305223700,301058836456188620449813013,24989077542822864908519858592584214,70456386216624323759461067773664432666,250276129730064859008012828,23041728506159402222755218484400679,309521760131547963826410024,111946928681,372358007887384040822149675,115170382385,461828554846790351815905843,3367340786149004507199608328756,3050356800613450062417428124213,36749823774544871690807,2416744297419720059198232465976,30992789678531565930422283925426745,30992789678531565876414272769593917,30992789678531565930457468298039870,30830530399284500837729454481379903,30830520495764186554687255288386112,250273620774712451441103432,116242420297,1938453072505124126963317885601132298506827,8730016586168116809915605981135027451296760738395345293914,138854074883808606596056660555745711186356514755169,12667950414256144000660689291850073084198294126,30506011840789780536677421177148016,479948568225676996370371186,70452816175774495827795735522111001213,479958604479581744309408383,400169500385016218778800768,70457359891139638563532955323616924291,115168023172,309522350517465511801361033,1227269336018985932251069680207406580730224767764337296,33207868737623362900625,696982703006230821012279327862065770959506,116242682517,3773381483992360453135567295126,25475914766627096899847914417197777,25475964356764217491943257934303954,1938453072505124126963317885607733932200659,6277823161468133746141172967394065328687099940025330995955,30830530399284500837764636974945015,252570114876495378845224883802097488632,30506011848043778176258150432543481,461828407164757958756635390,2535602251470738844647758500607,3783395033380938193657436934912,301058836672297609680687873,3733752895034952956850416653058,30911660023188307938907181638259461,691536856232048346561039060810368970953482,30506011848043778176258149627237131,2535602251470738844647759024908,75641318854102887328815977068139525955737164354362,22717170333583424789525594194350959,3783299521304960605267365434226,2079943417378112939908844408540075956081524,421298183360781625755791867686903402240828800472001596772198552520,2416735828444972180940004955081,19797899912666431536179420566295498,295005647204108173386585035,114097165260,29856974740725743986936139279012814,2535573239317157325638770267091,3733780710070000138491606799316,257528946778035864895001560,115168154585,3119720129029576518541408605147,2047375332365407694500056957029573159162844,253228318989209752806616308309103350754,2436488466673677722497690833891,2416716485631858346873209000932,295005647204108173386060773,231611678321570006884501950282909740913782353375958909475523163513708899898367]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 14853432974379332630044943512366181016274509416031668056143588265504720161266956879575493051498359242701005653338599573667179730759304154784500419050192806108240812820663358533488287400351552043908239514966911408061589422188708601966395015710641360185701751303041083129216050024275864047494346376355242978330904061951109301702277317996509525303746914233056622364570747056056004684339288601589044976910538300224505205544714951979544712749014644371563528321092659966876020808404484301933381512647283102667118703115402159461354898822259704506758875355492811002907581348636943480555460476108422741049537955578764051190725655358207518023925573642421403109868625832911257718546461636525953259814789458638352071154553378909247728515292789141059206240240903163288624774667335366281185752282055511533016323127626743285127638750892822398386940360838122657601490368116965799383471386964478083959285341173152720459552737762138491449789988388118974090428134132412132192601366350639460354399427310928342633261576000929856231130362692756740701904080852654872192773870000392632641032486972734347353550556543906620108127003066965088701246817962686394294128710134301282489763578603093557370638125540306950746056877547041431252689751563411833906275144383331221488990970009300455879310127658926294189300697254742716368425668328897488456975603709477410791189449903968371267480656177829966344443974728221585985931240642683429615504631475414379299525295651970467553386923286997739645290112466788085923507403734455074965547802864064134363497319830702330185779239552954785386401584859051589682602914006802750313168118220106720870406057156629637771858312359625948052046382769583351541457657554459314714980121655925931997013182251385592951431839661395908798426702737889654335102701904665217728719510200409318892294523346702656452517235744202328059496965969083454762575353041386120758485392259360933846109791837496658686910247438575185012500612002475051155974007104998887326377329578034160724948218774253202632934311953976206054376366826947709536023472247269920556394198594818281941302127698556903906015449018639146195427959209019076072081721371123800064154859415107756159782565520819478115734600454445544216996904291926324053132707590335741937534193969974339039324083639320148889314188652914302672311417719335226053081820027121636442485664418654601259924926649960280297376778290942989611273613858196643396575410897332152577321055812782180105689134568754852888248574953253871602165483520192466854910240819162185952515964748742128891134147777804584497589534205133502173374439341950109782321474986892709999867957553424986867892846399613578930919217922805459614193986420786483836843718511826137635580316580309545159432861895176706170794521170719988405310828805399217488697797059877837736868316062836889093758344034919782114988990336354132368301960149589939474549166742429118730247691600103499716102389632263487581580937357304075802570200620710463303383264784147911051453424154328582698126369065563242599432064520815516892992796816159583949091684097711701976479486070455193251419905742230491778984246144575591336399866756)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [421299188604338553088392065208665337760275518419835806589375124503,195868859424670205243167778,227305210955793596409877539,3723877189608053071699988223012,27585315141253940271372237661836326,2773151319101256880726643184679,2535573237251068093547833955368,3723878398533908723922275439696,2535607091896960308367111754837,30830530399284500837703066202313816,3723878398533908688737902826683,6277823161468133386720571383000385880466630904904319571152,309522350373275547270026452,116242879732,6277721389070644371707996287821462879243972445127408784771,30830530399284500837764638585558404,1911609144309554043844301952389,3733780710070000138483015849350,29856974740725743914825768682165640,3109858921414614335080339772809,3109858930269051490465220040093,28558900509164714169729300489082280,3763491271455589137245717566889,6277721389070644371709326732880701317132486982432539448747,28558900489821458297999871284516268,2535534551182082505856134976942,459410555597551108461860271,76938436590288230085943143167120981058629712155549204927649200,30550943060884408407481,258733444820560478214493626,630279672547641180864046228825055077079885029458942665992654722508,2377126585694969498077462336977,309522055369566930322855378,20771693325837365504181198795838931,15700851763249988502192094015317259921902179814,150543902204507449826441410601120063828541683176958,30551158998338280265215]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5990183901834887395099423631499530546278054656395889739631625779273673174791150519773303931050393109357042387647809673943918743310104291123409640049588467668399972394234374952355293678489037185771423949068311998551452702656918347469749013321028205888794488377242501402899397915682938125593035916914570411526949197089945433761269671216843469381396771312793865700114104362492013536702279164066306990593905106114048305090190775636734926616684388436199401642171260201031592126486014014276663269019474197195620515294572938436457145668744907947097315392459798883139494309958480460521315742266341764597840390975186690581751841116292074317009267182305178455672053262889095867086780472957341340016825809430699953000030038209434480910337924658426372103971776457154199195371534156468163337734651795619784319018584443178962978471410272388173647404134758803514606284151263648143852586874308661495633722099423037719858794502511755678896897348324939323685635777063184753195127091578734935707770827632544765050562170964677712813027565601098886405354698128842909252862178397764377861356172767376271511858461385183232055775556189307628386403133759145872432751637847967323491239234414203500797815413908192929126462244703050093526130622936073902895790073455215359401177012235379875370324682217593403988281546240056741512735499360356818530673810837545391936963325822206728883603684860797333496155257495468670543817535190891678623849864713746724999234318833722243670545403991310752868422654301850782014192477470703272797536745661039546282916208473422541728250997489543514975539584472368251526753629154210984201658820457688823672080660065377057543678560811875213438712895370135416789497971361865380103413091532759144237996930928916797404787094778501324184203750761161964488952351529759239637188466827938269342281835194127968811363066201615539203961801842598742065458343158932223308926230666094970997927474770922719755289480598406573656520790132978244781256469442405044307868761537957081320987848428027603396456698822460466354321253703792748809540344367721403978229216623162866946384416457681622671904372529414817747665379687194135070601756647151772834183804287566405542044157033014751612519027269301487414015623309258544882330214520380419714418206611826679691155385694007205697562584131246836249967862028437364052202810978660828535723563755391600249801705601444952177619853750949002427591070141947943540581540159099069210581548808580443856650217500933177719710920717782020054126829010631390701665940930184311442485165788125887165159232014194493544942278571339585828328930096794414084867642165806267590817187265400952388762315256717362191870451268236851699408540021941221424868482328691739529201125304460292540983604608143018297294556602605086119668852043975693340775926027619936671652059446757279776060764182474649617251059691704877412779336260404611407048226880871388268768735035089492529082897711934271936174461445088051207024427204)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [76938436590288230085943143167120981059838933339373736964298265,22717170333583424735482398665905691,3763492480676610742045980366364,2466271564641623431916009690655,6277721389070644371709326732880701317132486982432539448865,111409665577,82955507242,1339488986958289539853165676577596371572485,421290750929041939730261836471833276713708575461502133442727286572,51428221577890797899049293750547721529958147113594035890984927,22068380834827200363113491885987808,2535534550886862565077272664034,2466234090007340802053579905003,15542885326017571046040840784127591615708234613655850607876470836650802061772330014706,5076202978298009528271675004345078664172800429764754970623]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1802744451692938972913436988354512042801291841305242550656672941592028391300340198589218306084412191874435765651461026892369979411885739846605798290732893476000209391040803865514886091108412267300152602534361241555935283122277190775663793153336737682664711057643368503237097700749787023379419049426179759382866711294006732020068732324145885827746021728472830852962634932034891174559685939946161081218477859606875562638931828425897058556339715156276940953355832889674744458684030053806271702267868716255137591657967857583204588482754753864871422114331037537390165449289478524099072925294174636348755741397765834950262285546619531916115287929733429553274089181402074349060299787782347276064510540092906862643444590828784331373111322542165258618663181382137972016100806195969016290132644977531314273661731603975726381634525126150796172316074434329446702722485777642521302253729264824690769764896356711295387716320114268494227521159037138726050252571775310494322754190192973835503180686048685404158681989561668718645862017456804098669109554470541937935335249618578493387656880201881950187877014670268633256546340070385851782269180274416753876008481704483598665803009613502582523729389675186859960371947381062748270609405045731577868063533764603380760533037297978025186943542704302185304140797984116919725787609405303756338523589272315469621320882028888106948114618908109728051110101876812748051260490206880137776576659473314413688237263966810153670077325928629422623825581871716681564012890276780152817732286854386109136618294685961431922434155183073690515816909139262164998082561808438911378263043409944971802157871584243650555473385102128155355305194138726642704842980201651734669193722205436953668562239175580171822402330119603843459737511930524551243142144435276030471837898678709352619975191204933738645069404382482266527137927126458020411084262861168511202155528227337047564493663791014129362621359871580826852215469732473936019120430119539355260457162467541396521698739766003731398779890142040251645697741956051283482260323595234807200767039746106298455351660959184526808907930565411315535111024743673582273917780499494684995343495173768216534415184521216641782016236249793999576410293678312491756024430244647877724745370337831723320089386034011002400903022897644500301746307254629354478403562487052711605247527196457586085470298999035673863298402808165468494036530767808926210580400838032787776861728139890798008178283854383923262302045142988029004210659928415997051149136578167072263139804607486154417731846899657699478367219511472137787973948234254125102692916718939862305926035971371597204893133150520186777110292783339870102724656509808373728490046769671194457100383302698261410814202602073894474914299749809663432555365942983110777420840295300768700252819748318097500871157250067569252293459015231961860493178607171718257846086114872765)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28558900509164714133691705498048560,102282860729,102283253951,3773352469772257303688145934529,2436495720376259463445486868788,115169991021,3773381488715303467134850046319,84567300545,3119749143249625618192473397698,379621450313938518376618435,766323411751787643030761265603205917876443868604307908,5709671416650001142840271284790201343992961479,23041728506161468258095874416712136,30506011840789780536692826153064905,85080734083956028483959120700346538443,77103986340849304360926141043612719566,3783299521305122734857977960911,3763492480381408725488492255698,2292419178002394448254877134422637060823512,3763492480381300654490599135705,111947454938,113021065691,3763492480381408776077034002908,36749337333016075901407,3109852885197285618142229109216,27747218134218052377058,3654553756924295329479977212387,305885979580639835958942180,114094021093,113020541414,295005647186089369313843687,461828554846790343225612776,2416716485041508486718147041769,24583548243775866126092999677254128,1328613907380509462449221802106374469065201,24015403004543193405155310282775026,29856974723800044570495402229897715,2436488466673677744486849550836,372366714822651027402136053,2466199027616526871086307973623,116241766904,5397335743342004957008384139956039195459459577,23041728506159402222755220095015418,85080896313544063617944993504364599803,34831632655246777522685,25475944477188039748974511996180990,24989077512599129068293974430751231]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 23778629665571806288385509715140344167575494288557973859444767443699177342045625170771787304702589628059578424855919804253046864046917764956567863806628903511218846252990999997500422224295175099122886030138099266180750841489914680349828053801958633978774018979686876370599301601574175802451293465479579363906897197713465581370958647305618404562032353672295788057407741664026038974606235550355321378682600341587378192094747093211102789709515722851088485928323531479887356164803375400001471400771898365563456763409289240269928104738086017303279575295281853684311531525981204187734259515099918509467452750370728197052719344152511145201419875725996148213352600197870145246134030914917031493799344148237951498619549199561207331763977710846287379943573230507579644458178840704446104399390648496182199731914477912903687158966270371844035456071698705890347629205937276147003749411724516990875735530338400984787350996241233440580731730065486706681295794936409016237205749143618507720131928965550683781468635709285631472327963881892572289152056645426726761909696036014469121194164330202042079777111424726702392525892508767872865400872487890259622440554915880183962571554529032212385941447036776352575750859985019930478502637944361457330812419207948442278494517840255858976096560419831916668861040063694741814991623767282099377743643056567391577160692367168876897002212850696586126994462327716577957191014643281319546560780258411574412642902579142557446581073194828462045983732240481827737363130609561956760470266614926317131588923853662733475390462729313083439810655544051678932532030298430587746823184690885339872135688828384221874554365234211601862194875356930057945150003628293578403492419013172848480310045930422939126873890892095354265516356447050871539288298104493738129243963453104313569294462801164487409164631317220947634939292443186617139083242723574780800242357058115172164287236937869920046939994562099632363442448838431295968240258616104227313569650732028592317751195562870926001013692115822573164040242273361108513665317652142855549811215178068153899917283961942702587142305565922284032323515803280466821253472528575138687025056061592081775253607055314720928155750477084442358379259723231548263605066873760035740489557379524662024480232607371274956319335893773715753762966937460373039426722681979710085131734065212977392692513449210955960100217920687691217117997658977225758691021731876376316834457888533674932752649491695305570983501820892437763024798407145747000362293821271411484953483720469792777870828336741705410834384224911004316108201626027767337789661189992604802461366800932608851885038758223732173252279906538566571344256470806509997318852015769368647708651314273222881759224326144344629389472835970036405758546114843612747177007148735819370642727301863654323729910841193427179936108316084103290121806199910128162005055585975426627756430600484892145194203938951785958303119518216781456149989901584572279969063536239100185160976765)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [111949289985,2466271563903663596975080741378,3723878399124258614864468777483,361484464525216039005657614,32470161148251430590997,2228553225847625515833628432919,454574999821002989960436250,379620269776376397172644379,33649959941898096777757,3783299521304906568672933288478,696981374102783361978372380764608531012128,116241963553,2436495720376259463439580764716,19959772940113096557003625862896174,23909826915584906828336,297423793991242611088890417,295011108088938300936133170,33649779844097590303284,36601258895891119217206,23909718829193849739832,83086161844304760257265753474571835964,34684040540910610684478,33059484033738884520512,3773371812585659403318149388870,23041728536384761322409794609125959,16772098722737419833344466591986353492928371272,23909772878986988362313,32321614270791040506443,3783299521305050712447506160204,696981373615698460698393135481845781011022,3763492480381300700669818608208,285338963446067922303621714,3793203037191682791817545259605,3773395996563116707419159272022,3763492480676610709047746140759,32026394321216353147481,470287197922664710911760987,3763492480381246595901639006812,459410703171527897864084062,295012731564574974148909666,10304702164986902995967419068750436,680637185043761743939122031412482794527333,30506011840789780536690616122514022,3773396000105323967916474636903,85080734133505069652937873131429993066,252571493743627527547370546258772761198,270826834600862953365215855,10385831803405642649062245852813941,1911609144309572045044376443510,244596450049784783571246824308274928249,3451282950234845048733413358202835631750542187763966973591935955933818,28558900523671824005096054224493179,3451291176351585448823750880764725973927087325117482362279609500605053,3451291176552575315972015349330896609156490824779237732653632685251198,3451291179766843771252462333185241222476233927108500848942761372457599,3451268136475298053580598824341815768952829997955372514443419676744320,3451291179766843759266321807006830648938401823500804529095421494991489,421295371390864626283388225211788255251104644933034933059964541570,3451268139488429498184654125990092161992883057020038146172525757766275,3451241811214865812642486231689249253411937843041513354883709042334340,3451282950837741117332470346785336871677774285370228237088047886146181,3451291176552575315979688455945226865583798905135061343997675401288326,3451251683036883544183137799145743707826820666896188471373674224458375,28272909926677743480136319066934015243099196984518126207307241499625691784,231611678348503621260057164050993081111136811894403590579725995205832423152265,421299188236557582212698261337055106933346077552757876065037097610,28272909951363928235206675858319913422256941691942535814496509241003514507,3451282950234845108598347389542607107939478912658199692252691473275533,3763492480381408751883483224719,32174472690159777061520,30108185147923100736145,32174472685761461820050,33945143970446965807763,29517817271173190392468,31583672463447323908757,31436639013189729229462,360275537912893099765471895,340930363831959589640280728,360275538129070279925766809,336094070185633119124134554,319167042135229309839874715,355439244482743809409620636,423138205676134613663029917,406213243949297436000262814,324003336069786156507732639,379621450313938522672110240,301051014243997462827768481,297422908529495076428683938,1257898213499540007081870236323,1257898213499503969488221248164,1267801729533547841065361480357,3723878398533908715125376588454,3763492480381408787059264887463,3763491271455481050856539724456,3723878398533908730530352503465,3109856503562975099229216086698,30911660032861337989466484223646379,35049271596843900279592537636477612,84415795567524424396280674722102876845,696981374102595161235098419262847787506350,454574852247050402700892848,10385831787687244639828752843971255,493256788495342665231178424,4120007120223468589941995543226,4090301392622498481251604568764,4090301394983969988251246467774,4090301396164705704361229621952,4209138803052015969734732487362,4209143638755366494641562393284,115168221893,4248735956100614165207198210759,4248740792394188442878695840457,4248757717651027156438692469451,113023032012,4169481191609535217681524431566,116242488015,475112864947218479671548625,475123491568991181428038355,106577566420,106578025173,484794307758040261008235225,109798922970,109798988507,109799709404,421296174957978443015355897884474560156191021612283139854795971294,421296174957978443015355897884474560156174096650808535046350084831,421296174957978443015355897884474560225526544144640966911719283424,421296174957978443015355897884474560156166842800526610976939023073,421296174957978443015355897884474560156183768057365452079747734242,421296174957978443015355897884474560156186185909004681338097146595,421296174957978443015355897884474803663959389536101265274699684580,421296174957978443015355897884474560156166842800526610976938892005,421296174957978443015355897884474560156176514502447764304699497190,421296174957978443015355897884474560156166842800526694543044549351,3451281305533781302512056047282936741981670791041068861812454724639469,3451258265255759405181795515469615596799566366649394896901484506258159,30255578934535570725616,34682797512225863113457,4863988760683453172,51426750325299057082987050134214322101732253055600807222614775,32470161148247404026617,454574852247070182097591035,423138205676125801732086524,3451190793542450181110414661250845771613167171974635679380805369371392,421295371390864626283388225211788255360069964758179919092931009285,285340734711818994744171270,3451222059133424610527146674767570197100255183508789897808202666253064,2060145022143449308805405612809,2416739461273719756116578147086,20447046011897116604632826269276945,1897349295007227534659548546582150592762321552264909983756746577603140158168242962,256319725251937743998360340,231610021605867615746832209471214521974622644230263414019288555119079198726934,3723878398533872701730917554967,85080896313483610685307660605618068249,2416739461273719753907621894940,229723062631075843718978333,80271874846,3451190793542450181109683910432180320154065329558277537866579356588834,2436525944407211570107343936291,295012731564508993519983397,85080896313483610685307660605617281834,3451282950235041280000199636331233682283540301845493387881730366413612,411048357058066173695499054,2535573237251068093547833760564,2535573237251068093547565325109,3060342538067312729345789696822,10304612958346393861710747389565753,84415389364680805606876328701983333179,279811905220486822755186768686405524285,3763492480676610673863373527872,28883300214535773545715035251448641,28883389355890008650011861386042178,102285613891,84416120135610192093977317069605346118,3723878398533656513547049147208,1248192555935000891037739943686800927867485701320022875,13381498030712307042785047651804324161397889887,24339961177118137820708011818654561,84416120135610193865603353880189967202,10304702164988673919436088834693988,3842681951956134581177951198053,460609592719251970575702886,2416730997464582686627573930857,3763492480381300674281539541868,29856974723800044570495395517995885,4159633292952730481638818847598,244588337076039802588686110220977740655,2535534550296548722721964989296,279289906678997778231401331,299846662153940440689711988,392916535835196397548018549,28272154980699751883674475837086450696114114660837483579745341485976820600,421287938664849875624097583539539013641690362265174252927979527035,36601637270827585772413,549962108708018707482251286044621739858814,82955901823,36306615475246240865153,33649959783549092666243,84415795537818699746357208496049625991,10304672454428764718536550725426056,2535573237251068082550569999241,2535534551181992440460926032778,4209129124560900398920000543627,1257893376615039338133994118028,3060328028448395935792596392846,2535534551182082530049686674319,2535534550886862565077272664976,3793181271361012626553894804369,3109858921414632362678089489298,3050424501049698372588841573268,2268127411667122595333709863829,357857391305911442713320343,4549874753373461475668332866597104210155805606,4040787420632753455921579236264,1125473186273193690495435806302118689965776031868656556,2287986436843855914930518727597,2069121502376488532258625379062502541663153,28272653800602990093194509767609982290425877715621316970109181817040837554,28272653800602990411974536182153906641143993394624283076410260438723238835,85080896432399607344587011642351164341,10385831803405641748329126239181753,3793195785555478722275456654266,1897358344135595315921971233917174586438459976759373166859013263351885598416608187,3050356800613450062417428782012,1350402617231220314772453588674158735268798,28272882978252621239577952301725724967307350707590313146571963821173152704,85080734133499023252970383310096473030,164844069486232948137899918192171686856,20122596786517113258000764537805771,680639844067660772995213827211660831628236,947429195426357972899016057920064030120910,231608254516122176530166088892703186862046984314806077833239287628468799314895,27452052210267646139345,36455018197933184130003,256315592694814884812987348,1897351107351103057571928282069275929729707517339075411092875151536314137457892310,256317953878056323930561495,51428074437366787300943067113865089345709441262538632377310169,34831632655242214120411,297428959638095568348847071,276876482834883922386099176,13955308070362652726132898336480233,3109856503562993133419739552746,10225193418219527299371861103900852836386578946086748232702,28272748166998544315053862259983993272882433423328205480808204206299061247]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8994530519231737319266237450038262574242614665532792528029242748977579554272918825793114418058315442198408744202835993323551572641733476624619319354869364663674770926662649437466448027686152634617791322887660024293765424624424125463832491789645603730644302536266619255388459179561568841203083630140768327097824284989074864891113732540070900363065875372693837787867557492026601530616288624353162830860642910182236940201749272850025445882210160492511783066678482024789367125682664587741910424719734279077091839653402959340107397695522615522751845581092897692602166682179775128326802023991212476677450068916637325195456818834372785724103463122732290233892184904225726476942396040771980504840301215360181763400267199010533554817166957804838981153820645187901364093072922822053611503392004558236285025845261237502607527072084738198192431099872760479796508416064619029977682409372010211965163061089462071159243421992136085005120486766449522489601258548716132706745298502669319490111213897104882306777235785358611382515028086834294653247816628918444424064735714816259942543351413372161851859014573749231029498599534327982226056259882751950244050253318629134713398530193071395855961407506638767269315345115665649609304735845392570779575275703940030599158954898612424430825815842223042983268151269968589138650893761631449853138567887209378514643150030332813303562055669859106567655738697294545142714936421352215720279594286669794223719495694480220983885710486434597378822329381096439741334990756635321025586769249781421245336100193980398580951814375949237768562685578183833294520189753267585027399849746830184516270547244269370254913153279235581077459287771885670104152975880063968315558746855125897141827828362094122353047240214912782420810600563801540692076348353306595579874269971901821746870175001591154399156105568190933360312600036962422733304038822880952418309172914120123835578170107584994988411939861715771389099355547188903804368540745256532062613766318224629433732197552589539429949973313367440734986521179415342612436150860468759029781456892091593777683825195390218467727246920474544589412587521871425430781077808764232804114442178579160789121577302844584236814320293927859087734084653548799742442708152671036618986271816262377795100931666986016619425909433432918826718048668338441323598708557473192907205568991607987192519002007488106983670470352372076202144722074874204062339818802284556011451924328030820988064687471194390318214507773690386557521922267219936170025194003304554027748652148191791944530526544053735704729233802700386553225657897223408203863642901895880982847933237063953164552239937273248816111274707905972803320892559930240763793183307641791435201327749064038877551629821406458983041625393307075688698166990249589823087893599054473728348920901185525514528697572618643898993156297991751458966056092714183140630212769546673804864378284209108331292376700680732778435061038762136234193562444258315558987885585991742153521723723955231814881273672996673734175657004279047492228837828367844051642512167683484214843059448380317851363548260837865956143434286621229567828465907176442693321337805235247508944071804096872716469553658602817718651873996766546995199573969794401444926416077096875995469792116141116735470995433114838668600850661827973733297726051302048430269725255415807242167849321240658797880986894901820375189483162694477091024328224263457776413216480589040085976692772068589174433112337665284052977602365559491041685344753625989729058183150684022595272546390976727229579582298978975484523308779551117811828546648482282031709956191512953096045059388973445765912421949748184432254650258437789290866952052661419154098416905824932739438714044338858342236526221692472034286238363775584819245974320974634568943851510071705167879323016257796860908700320635831330776278104366714631214241009367104664095138283725776384574498561988599353633999326306113996794332678378625462256975744073)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3451263203979314458657187568351636739597846299928371083729085978811392,1897351107351103057571928772482815514465115444962338944357494964645017050845977601,45676966728519847455252540986664868638207768665091,3763492480381156550297638575108,85080734113695610434880810926968806407,2535573237251032055952574290952,2416720116099134423836301368329,3060342538067312797528396536842,259947093583189105867267084,309518217906306064357268494,461828554846816746537982992,30992789678531565876414268742540305,29856974740725743986936139279146002,123626479682905264308842688850356739093,3050424501049752422387882269718,696981373615817302942164531988236096936984,34387865828215995046937,3109856503120091105275994414106,2270449032992933821782380903406934020234275,1238086335986491268133580741668,30506001937269466199600823354563621,24339961175909212001093382643948582,28883300220580402643788181124979751,34093618750726335110185,3451190793542450181112606913706842125990472699223710103923483407719466,3892234614885201898028365323310,3793161928547610526922280999984,461828407020607583086943281,3763492480676610735434146159666,24988522910625383073479552463051827,3451241811214865803663020171928181723968498230832670482117659498290228,24989077562165678022353925388409909,3423140386208717881,164842770877160502116455030367368551486,270824768565526694137338943,270822702530190434909461568,309521759915285021760068674,32617194547928806300739,188758245887610907264672341348112571462,3763488853161210035830299434056,3451251684643919668156743491574640734377720889206143064460286810299472,231610684321808136458360137441973795162310058612280972446749054698667293711444,3451282952444777241306076039214233898228674507680182830174660471987286,309521759573011450078993495,17525824341162468728607610947968090,309521759789204022328335452,261155133526676654541413470,222466703393909317098970208,233349840089919731243097185,24340010752750362402902629859859555,85080896432399606900892277393736375396,696982703330798934589699265315005591985253,30830530401702795144782082156174440,3451282953449015376395240159947564619062080252171627759068980878154861,3525804365175551058874964515952,2822654423304230979103673425009,224886768498103292825082995,36602447773617727249525,275661652219459536560626806,295009779797257610433043576,24989127097901136677734560738090105,577178715886279451109385750502753301634171,3773352469772257303688146197628,83086161844304760256977487909752544384,631635859755516942799583184777927449517188,3050435381382074904257051630725,696981374102783336583550101968689448754310,36749391391605303516295,3451291176552575303999393936316139903231884866917892849933205732498568,3451190793542450181108222141153239263029995774432074597236843794570378,10304702164991035805212681543064721,44214974365898902536844484252674918008472383724691,2416735833167915194939288624276,3050387024349290319090063023253,3050387024349290319090063154327,23041778062448813709110373809429656,23041728506159402168703226862935194,8600751901146032489903186796158110,2228552017807249618943145876639,31288416254140858670240,362686601186334227162307748,5040545601560716992998840440027482803316923557,615300976753017211059428764651775691267238,30830500685096632955841576960924839,295005647204103770776640680,30993364146790536740119027857890474,28272909951363927940967532012069252617454312479083172559698597781751897261,257528356446190115056557230,33797732162838648167603,85080896432399606901774991719746804919,357850307612056555664678073,3723878398533872664338930375867,67797524626382444011397843746247810237,3367337155682124784364033809599,459410703171492704633396417,10142403270453787094221273487940802,4549842084271745955562990895324377148685491395,478752777568851908727479493,2416692306082340262380816702662,256314707251099346485910727,33060384707474399075529,24988770503469386293974805406063819,1897362868810382400924226609604154725200741415329854560875992304755040960514006220,1260165177169609706096111527340017896493736958324055246,19797899940475415060339222150618323,2047364698541441415172483304642159219186901,62082439488402401265774517267381058448408341716697728479418756148390008282719677979931564436574920207622207642878,2535573237251068084749592993076,34156845574283226997105035301395769,10385831803404314033131170755812674,25475914801685945668672159140977987,253908023169185270478725872963636600134,233348511491954676949622088,766338392991025824918297623314230777946273401617161592,6081520053106657285225607780131274783977577101398316457362,3783299521305122776650427080084,411053226980487224038825367,34156488999187795608453321167871388,2060165573882382757501375749536,2040915071589083196928396779623800943170902763248585530805876185959996864377002495397619205140329653637272250912918980716153375694303,64488576408411136477139950942550979130930994157046197684931339566631086328950777587191501008987711779660248784383]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 47573959384671440150291359837884564693998857494944713351283434566943178141271248984495965894654542730244989842446808374274451490905152339921450922580803310813613077094382554344216767517662459934798204741081867845241787013140462156341850613928888247653887102375714262605877661284634632622233051118153126629623073017655502014119617905367764655163587732279995370779728671428791215252442369309158291274955380592712026860946668494345870750429304331456832508852162013434071557006334065571706887887522881377453484649190547891862215275192028874259206456531060538657832642304345616215313286061089348640253681023103495671775806021520267855460265198848782403879665636134729902530994456642082861970156861819825744118192534111708467191634635137873660970686689639045488570617722979776286510997780030702082439158815568484455177596998695167883592650951476352100628586437012168048026424222208170895502593086970701980560358573039270113117529046067926662937490250332687245711554187916030874214167993490237286503077238237734345418686967488967061060378049727678978173097245650887811214848103657862356827888334834894384452259198872570002824811446289452349369564808756240941541338285160868334572691894554177426648884097171250249488142353216625919337427507490695530028687669904075238184391641410814276067695582314844481422403393399988093205998714728825450525965504319581769279795032575153506645354975547404692139458958372830887653713871433100617197987892327809756615855410495952707769889528067996221197292172313747489063836759688359498171751595386326503670053869909978126760758769027255576027554502778600910330693732758294838227014839650633964544051864411852748694797315730781414372676628906240728292215176410112444209092384983167701373849180998763921563715077926194327803233267833253761060643695588954449752246567588696519653875462626457273705104558063513634196036998072497829886320643805369020078516113208201770722378426707160889733308255876676278596931364273418323120524090234212444593953107904839381936925686015550473789038590959072363794628729934839360078663766308626722496439740436119073850488085031705259294789331737289285374055911605289472843718070930046137145146456647367835942777549530306274225455631779980491742763791614657327765000808579334046136462226778246293981013414242298621134349314753133364007559138829779786116091686390082147806936993591498523154353769001581024555694255703377310948429499933551638410602914683197932946258240246997537090324695463786467556742882813258354306800202815380360741062659234543255286262072654952963814475962810497318747993277231344399971769820964932625200033070108119378338263696864763618572105640655354478886223935226214451172610150950802146449316274375993347969086569670371103803427864193575991607242079474966739716209322707783801752895569817356793838585034888163260342101883257523977030389546507574295185341689961069774121423379031229818761637081095793661063756884888899258011668244637360211622684008398517893884272809843172478133085583047950700875655842970215054418134287531032185145752753021200633728134139131893516353293684732177521061568782634623501351944542648033437078974433980972093739695452343306756063053243115394454996839686553081456691155927566017349815497000214990538534930736748097005188889547468112583137268585539821616356870324708)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [34156845574283226654767691946827352,251485055405562098671296102,421298986952403397789360709349506413543374898733958104737821662830,33797822254624552361595,276871759909884328860098172,2931567749578026543114636861054,924931777783629687219590047155542843048823326352023186,22717170333583424771511195684871828,3882326258719940343936451813014,5709682301696517132684382637595283649372757660,37192960029470452227742,233349987663870110350122655,680645826161727554313344410589044968660641,51426750325299057083014272723567878317222443149642789683109538,421295974385000965507414413903309901628716143614100606529666195108,51652612997558112591525,37783417916627104865958,37783417958408547638951,31436639006588096061098,459410703171512495842434731,3451279660431228178659418005581746889583683851424939052373672756944556,276871021877967608932834989,151133585935835589569191598,459410555597586292834475695,276872497851709278186282673,459410703171527889005485748,3451282950636481480083545510206845708680383992427449924481740448898741,454574999820965605759786678,251485055405562098671165111,2436495720228649453464509324984,1238086335987392001253194374841,3525804362961725590651708677818,2446459694656197445091262078651,3525793483957514632296224038588,3723877189607999037300553326269,3367348035571725408464978878143,1049896472307865294177635114688,3783298311641415384663353433793,2268167311384726566704895467202,231611678213728577121920754835174534888748466374679645496080619019615146516163,3763488853161210071018967539396,3050387024349236258299932614341,10304612958345950833597208045690566,10304702164989264179202262459260615,10304702164991035805239073043881672,29856964834787577992600490628914889,10304702164991478743359784409112266,23041778062452503310179474363817675,15091123008167146522075523541245644,10385792185695245956060604315508430,10304702164991035931339861804752591,115652977957319088488649421132820258513,85080734083947566003203784101304639186,252578308395567443210233831802985684691,277154422972770233947747054236986678996,85080734083962073113039159651401113301,70456386216586847059251190246918004438,249922448552422045979533735536020299479,1023691663359497750948041213714282748485336,5575801602602520441315007444661238847437479641,128617809089700860333219428829049656055407378112222,124232813523199499542396869181042300533244967460575,1248192555934793988723529972610682611881254232887860960,15543159560588317898536683393784927123887375402838226222124180862827979470745497411308,2337514925536680037839022497519,372373504827760416759914225,28485195987986680094450,2060143812922481788996877983476,2535602251470612715264715300597,229719520423813146037165814,281713808976379604833345272,279289906552890390252822265,2080014525801965732132583763304575209905914,461828554846755163417288443,24340129601038615233457584094715645,696982703574088819461061451322748981092094,696982703574088819461061451322750323269375,1257898212318209692665838444291,3773395998924552176819246735108,3451250039541023319183401781867559681389235080915928083189464350760709,309521759915322405422931719,430393531643407235837730569,28272734695252733526339995137251295677848096890416423296983582050811289355,372367009952535204732903181,309521760131528175302450959,2416740668871193653455987449616,1065605694123323202886403400936096342299163153603370772,1897358344135608800834630622778143279393109467908358396283352659995780209852718871,1822466577016127052733388955417,421295974066170055451865176836592498914310449014534967237203107610,28272424588394347984758287643529880138715944022348767855295613097235881756,3783299521305050719057461845790,2052706870075767089502581215747750193045283,24421288964529243791253746905587499,1897354724970117652763783361691848785515855643357612836179791431175036172342566702,3763488852275622205095306239791,1101550599175946048341196394358428996023211274939146034,30911541116865416832086569659440947,23041778062448813961316353404706612,3050356800170584100455439966005,3763488851832612035582506213175,2228535090779325313723062820664,696981374102545613409348063619647491841850,3763492480381246611295070232379,3763488851832612105955277446972,2436525943521749829174854393661,3733781917667456036819493723966,231611678213731868733637163844380198155349365703625586913638008847889156972351,631635859755516942799583328910709858901824,32322569069099636367169,2258198499187486286597552512834,2003702221067931203592958769146750083538756,291385954105731089848115015,17663899846303076964073697593491385225784401737,3773394791769709966293831425871,84416120086088964778120943507185508177,37549733305516216919355087254947757763032488670834185838087652401700085598,231611678348533247774790419627477358786096091817749168073431478285181138149216,85080896283817784868445319669868371810,10385851605610567035968202602880868,3050356800613450073411470663526,3050424501049698372592063324008,2535602259293131206179828703081,2535573237251068093547028455274,257529684737870812538511211,276871759909884336914472815,301050276284162521898819440,421287938664849875623562273089994296919937801684497646366671347569,233350430349677100989063026,85080734143383198392956350007671037811,10304702135967960400221123665076085,94229995382,2535573237251068093545686474615,83086161844296297776240185505529601912,6277679483068732554074903029338796228602144036666349035505,30830500685095895032000235791359986,3723878398533368230394339827699,3763492480380958365525756190708,3763488853161210035821708484597,6277679483068732554071578985506468454901816363931916410877,156175039014244787901818575292199659832176537938647531238595349221702627081435101721370623]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4210457168479056222463531890211745932412931236339650107706477470534278375499173312549666432484725426525365599660919728779250871239457828634638780765782868894188147612196360634533052635957273699649013975758554282270869795778813085076058580589523466667335253723118575833316311268893910817205326273093173187623888275197300949993401318474663245459797836062215598958284629172890480848147837228996940126951042251308929525159006096077526889414960010264067758908255435526664248003267273687937452925973615073324975285983475307767138799941446494978023028767162203139932565265814984621322884736677552526292232172348029149404649905363624440471532211855033674186653146428535412350750958305821789054233514762541467888878427737560925022221314293046452501335583239438218866604007386718263450154100739647202083499862623160068070577022943722623505979928074160303986407298248705579743939970199953418905218184925928834886817054533701970870322057818113003942455447735234790538702775346663399718868192290040302023069670658658642005074951931788201771779174170249768708657467939689419977105079610217406914882666627653646638365748420515878432427491348278145919233663630260092818054881441418609859649947877972969810647854665478166191419446356874542405774840175311680351985296722804475058416112608607365945122195421586126220282864479279344318947829130039273643178720696808053536011238994720440218237196078985298863996053212773877061818105267734735817255415010418208174041905965804878217164584453591486467677944631685672416179317429646317065512234403677394044750099115798709413852100061232113570230495951782338611531899732036592021117201918337030391670791564778575941078942366696382101456419208776488880605747002950560912477196371137857390860588918244749536942737455158613920664737861322650976286269072381947431219547297650431923338215700742958215783344994313501226512738380759453483268920229459460832386550178080558114201705333046140954721249996432749270473444003334112421244713299250986676628640119175555085056661025777295524673368042637674042166740752960654214237064606596225716727989128375551797571058646875893158988393332132016282962301368599495447521488844370763235260536716370331645368380686105314554213957385731392027509393421088691503731496316517039819865380799551581695597829119046402198409051413325066939576829131897853036602765035876585063074124667116475314147476485134446526835444949161847422005134508350240173257624421528980541900749267647403990627851872045479981113931001200101496790779269118771265716003181439188957756599288524204514927403934806887553527073163579565754968833919076449758559407192667294784216798296538480321754585581450754983037856461680980174993069597119124294146830235769240023942404565245880323523906014769895008421117606586065799513443415150284683537536156780628031102020753363936878685528694978423786429354173236476430486678692113036723132487673523515222149386917351187884976618237384934632127725382784710357701459100364259124093710591691404075154055637728095504095930463765626799111800142707036962391918409507410495591387170942133698537869995413028576270930145891941250901935766463645917638477656087600754543371182039818042510074255486861624165401238290077488073606150195934107844505264724757188678566744020212439109302538628295173890202602610441063693778480572027570683386813959200257617810505382950181224962087805042702189094410975223358820313495242733)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [459410260377623521054335003,28272909933260364311193727398453754688200879920850431332536664889280602276,766318296273038641854440794129207575061239284954931396,2060145019929713888383025193157,231611678348552993628905257711455684634346321110376494951798504932151468662984,28272909931617270945585606231106954995784107696173759600770882333506969801,233954513109743548282581588538159014090,17039707665120274088873382851348301961787220173,309521759915375181712629967,301050571432061099081244881,29856974723800339592247008747102419,3723878398533872686337485447383,1897312203586702273992843517812016678870683578872011548837165025052618072852144346,3109815400085126236027799544032,3109815400085126236027799642337,3050387024349236269293706846435,285341177433676756256202982,2773169452988929417928004313322,231611678213728574711489168518035267354071594310501336765838228519470955929836,3783299521305122741461758976240,3050356800613450073412544405746,265995560126407549630193992,12549966894450029176332165399809742489451754368566486352597980697719325260280772329952729112912201,1897329392027115110745040932887228857991895821040977302268478596138097892730741068,3723878398533530359980925165901,128627310138254399668458335252754284172585120604494,2080014525801965701904715870424972638724433,3525783811222792113366019252562,84415795567535306647334745246839349589,2535573237251032053748987634006,34481265074602114824066930897625431,233349692191672781339009370,3783299521305104727055732285788,2436499347153718307328715694429,15542781571782265028549374097916040633308238677064740270833597236094091420896833249631,146896732600570261931059134124626911584,2535573237251032053753551036769,22717170368644487329777069427564898,2822606057120726298712267989347,2436495720228649482054496199012,284124281611710407660216678,1897312203586702273992843517812016678870661827387847219382006568539764248065220967,25317301314020118657693230816811795762749374133349353162449860968872009405685019091305,5298050808033765569527692026839761038932359165484502999450220413198698,5405890594702368128706360087187839561626907743174665289374634854195563,5338490728034491529219692549470290484942814960706757157300873773097324,5298050808033765569527692026839761038932359244072946298579218357723501,5513730381370970687885028147535918084321456320864827579299049295192430,5351970701368066849117026057013800300279633454329584144412427633697135,1699015330729597436262997580606031715438124014800059529644232537183303795636116122961822556528,671417286137377364256310380858448275022538797713473883173146239345,1715311618540273324953145146113306740726535764873951596952093118255438994405489164093929759091,231605493601892367430767030982912192244958489216948261910428961215982193549684,646734717777559273623985843120088017447797759286302370649416311157,1897312203586702273992843517812016678870683608117786190627581227454422798563418486,21371255126686606482388073818576519989745345913189629429556916612155297302687311405433,1897312203586702273992843517812016678870683616094127820077991342094456385727308154,1897312203586702273992843517812016678870661826723638929140221284710410672062734715,1897312203586702273992843517812016678870699949647740025124236993293413992139792764,11882470945724744775583721116631755807731896669753191719405326516207185558354291095403259653923197,1385311790374086578977656944590987277719875554097082237164052637714600703607404123503114527102,24042854730724203960783940610222812044808196191838561446256325252155334243813231075711,84415795567524424396280674721834377600,295009779797226828402893186,29856974723800339718409384119148932,28558900526089675608294316799992203,165508845783010271029999256279255359885,56375556011562765328782,3723877189607782855722345996687,15543100236135195504899548539010010344092067254254775530009228477208071395089740374418,295006385145924310243320211,231610021214899020320572431539092621480621458201696148003349467754429640352148,299840317266700586930938262,24015492194255641885658020816920983,305886717522460378378936728,295012731564508997546549657,1897312203586702273992843517812016678870661827387846912364413607086333127244849563,217629080518937895750246812,15542781571782265028549374097916040636231955668137015672082697557514266461395315007901,3723877189608089100496201884062,10304583293723303614053386203898273,31732093114755835896227,2416724952245188803124070228388,5351970701368066849117026057013800300279633468837727087552291294880166,950852806093569372071737762217,22067737062483081221959263700820395,117299864851022093011480926209895638535786765802094652320996555138845497713549193731749602706470412719,29856974723800339790458168908751280,299847252377682208361980337,10385831793732464285973217432347062,231610242556102296647451618160696122856755258173987551045297573181957021278647,3023906820201878758055201170547156778916911089667486301641317615475250665521848762,11062411053626450785311927541884719139659227589,4129922732009881355041240916422,10385831803401509659648809564414409,3763492480381300654490329719242,3451251684643919728021677522914412210566657614100375783121042327642571,249132992264003354370477681047849870419290690682472511677188238871450297361490477406893106732779366071439990856528722832837255633,2456330566888990515666221801941,31436566948994058133976,229719520423813146034938329,10385831759876343176705040727319004,231611678213728574710998754978450531946143971046968072146025119816557567844830,1897348391485809786904672928681556390195938680539521532679717343015652623305843171,15543129915099485356540167277116569298424958956334707124019368757276582236646353576423,29856974723800044570495393638949352,9024387426292149115675112204876121785485342576423749034474,83086648671658897935008112876353790447,85080734054256347578266549797810119156,10280480668784062213787454837004591721779868277984970766569381412726070295442340696245458392195573,671417286137377364256310380858448275022550887562308113395279110646,29856945013239101721368796059967991,90624074787994814455689503248164587532471642137085,297428959638095574791594494,3763488853161210035821440049663]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 906050676867418986054876619743570821393351908862177747449400126405411517247795105532476069699997616204792279879596095849394858188085939393242929756052299089416815941361405221403560158404363787754575599973971208029527193218841019627454890792442936713192763855475259498603745572852251801696972997682504361699945555641964852736373956023866751012193146108327012339785067199479397575440404384373586954774424194321547619977330549811707391973563356348952978246129059716231647590091089043809152782453483458387229275445998407072897338078436970424448165449878809095401560084110500370979176210530711814067497982032725671069884900551528260894839429198716242643442128308955645141449899277108517878800589090373205333879216241062359790456374601642408844452628138877167800856744349791321225945871408999030624148983007818793976068813629259718057087909643790680360531223749821738655561824830242992898610178001040251107945486611542683776856245870337686647033803749376570191246488442697507301108109514054409137132166135090564197343376740095431365826817823907628978852739201204142285967754477741957870510180188245222313159463610002410385053854473446094207960609013830968476058961763827835874744023424888705128993664972399945467085112636567707166528158338645817203938063391979130469980610988111021672955573162097323824350440446830989131111424910925977202306276754242012121578235758860244917110169642351266476197560889134705248598410160706183307418277224289467943902262214294367900780826979805935824616407431458625218292884326232797670859303723965631513510593041037333056436606626647412529507855398132285860404991161272110746102986159490154312405070744086640215600299102538069359358854709418080496557134250804703065034879140400161841879775590209701880135402933833708385200447301413364367042127437726703294596785986973937671333193728375832022525010127790096460051570274416498042006392014211310571199201009162975137821976164924319825137859651900294556613145714317321280062347211717884192455637061763232210076031244355142170548836363800109653901080048453147436767499692137776531615342732973645978867339319951070424917300153072037193580361809175279061947515388114544090213425997246244763286089197660666998640178515791830364069076010790952488163627503645556394024224611283597059969229555137117260193860025963391477798058970409544566257505936884647801024802042737030677085004533698330021991417348833514594964245957040162948112612557647934052466679936876575792199178240408659575047329656214922140449473247508427909133604859022671670257896051818043688146505013503295911905172970187930973721291090469757572265250876202367969900324767705682166361474522960297558383094310725234511251601339991743835326325424003381940200348326592680012978372689863814434375460185159943976708515704878059078059899926795819867610033431486025938315444928045754124937229299199035709199962234251568611265700586018995728170535692799722401927834525732421912711888952118297388518991793145063943649469064346419060786919664688829896569170312247157217297286154784217087314530694010795990359807897281318081011745910468923856764220632609720001651975078757212662673930027142707812410451338871600128223149746552414865520209020013242807662651807212943621138439765137871251318402549801127070670488975484682426825909734651839331174865527804308809930272159015234925234418)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [680645825918229661659851106907545137881603,27452052210247781720580,3763492480381408787072150282758,5351970701368066849117026057013800300279633476092757870866748647023112,85080734054256347578266549795394036242,270825949157147413696127507,36601078556171745665557,36601583168238294180376,1897312203807585121976335684790244340515991564242801476886075980777138652682560029,1604554069186609504696944337438,270825949643542771864478240,244598073632907526755891784118984548898,244596450564770259536545607847633003044,1355841814376403759235292871337821303611951,2535573237251068093547833958960,3644649027684030510063299109425,696981374102832879579648575971041341121076,1897312203586702273992843517812016678870683612106849520539069715700562753741562422,296214868171627981108355639,116209043228284252999544165781313724402166207359355685586828041984098218654995374300501511330580341311,3815253741340480380821006197053681351882316222244771512989521849492032,85080734143402544896157597950016791105,10385831793732464303987615941829186,3525793483219698919139366249028,2535573237251068084749593453131,421287938664849875623829914699482347275266947733966311594337936003,127326466636040315113876472610128204868054147949978496804887923124811316885689225573507779,1897358344798419115975405978704997599660172922923925158256074710846900199349986003,231611567839718433709845712243459827315454233952507945352594535803214353048370,15543196614056873570109878233264481215607738230095311856572779976428632832415628174144,85080896432400815827468505556939219778,231611678105829544655612334069807577392179923687326307592828476238030082843497,231611678105829544655612334069807577392179921577935887257347249141542674146173,1241473706849006494244895249482318752293761,231611678213669331324214893248475860796716409923769614038768849180839933551497,421299187353765319232264004012503259323189899191263944838105441172,231609359065137129691878476400311034425576618482323851512150951342032724861887,4697642929254305880988077224124963521762886636277432401842987037287580776654638143723128643816801740675523535,4697642926519841851141359877667072332401952481593080192106179416737746342837462844714839698526481687312770047]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 127129249904151779555422151818936340069176936465188400213371525985598017992456540340324400460183801503748123254164824952910647905291246493191644069665679225115742570101744139863240786013557244378278729342735651347251303184542827481770679753762223483217495590745287267382797743693257675124453600808353993420643558127578625159334754375166013949325690046392130986238574117736734547851017364936125787871558317126974627811488950880753122861003765531946484427196576682795806454476781178639115748674206361260915232590331544506229441600050086808103984699410214082865743600897215577771156306492285392333835006881846158533249835091835922502896120323845401766255452415265372397306193691542251096383804093399957347396967582841866822045862678255342685372582475725148416720363347325319983067643142523815230008643223487711077418789842441182706763515973515755888621727417954935000414734028674264159130341977742825292925572922626254052953625377577258936714148690014981197583737883449915011769558960763440153085325993951833938520067979095833788970953046461305052894082508278422914745554392642524148387848885068363907845982284972453241172437236543386315825751902128532543261886624268290236195883097361116109862828512905095771929812578246280982199653729241915658130348958669869120329867879736444139556618708771136205635421326126582957819752835836548666576979808587427609725527443810911901528992115928378791937221240191179593602097792262254772844119285483927216248624276856126777855887298027797202019861685415709851131571700896519635127436427444911692079095997758849412777305847195735952655771813417840233171479060189951637457796705184696689231969676295637056864458496471289311300821671683261364296561597444800314429018471812497848186507578417618709035420271944522646857654809959360845764863573251711545536935259916265174271308453883302593675108373279877713810564005138526981687547464071046568926947092250122023077419845061517128456976869049593592535386717156780753542471246096124596931257612557120571782834995689250546561678402049674107072714311384501591835119189646255354957207801337262766900580433244999948875084865322787954548926037655866284596353424767073439313307465468546582650387237717763302424581846574738712791738924963433803165089262636219816281491235974067455822486942848808494834718642105075797369125984158678781677933736933109770089802110979063988965441791856682347452726037994771828699728695889974927129624635633858698374097976066272332549283813689805038158064545651015865599154445077049698420156814447702820446948162307935783037110585541008080264733849620116056174794392215113615440972388743271118450308358970585266156903540997427166911469306448574582097153585308348563963903476097402880064459676288007557367893610970504202826620507964447207533424289590102855691150461203151699081409105724026229755762977357216282706351005909394620361701480844615577389699623037725014665408014831591094588714484089001842429324084119550)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1350391978051865876213542984664092141954071,1897361962417258463285999518598412538309875735563469321382627784726715232229958752,36749301304219057398986,36749301304219057398987,38483145927140026362881962643857726972358564162480471382330218617081170130805616247726133227457906403598532388089,3451268141898444197819076517869026876486616598541880268362861828285741,421287938664849875623829914705466469711776154012128146616356873528,421299187353765319232263965898884322184404617483952201889645241758,3050424501049752415786249102751,3451268141898444197819076517869026876080938660848759877723170295162332,15416453767772203485967539201746400,1897361958552213105925205047335118338609291254940803094164146165505763149481944571,8296857342723345596324189372916954784859825663]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 7920802897286608804766628014509014694621920812068652796477001081626389140033426421718122996003032952663255743655809295808395858071574260309649824283053748695505607946665757986789883561872230633627189614290734281840668221851078211000324355681031599185307516203721162725101415342015406445695855964692792157961065259268245266132295407188263967320450089888601118947990931224071918259538452748042620728318688767789292131174112709297743057747389080252766732679753022831295332461988350066462330299697554630481207437688900744825987609698401003972371327114528351266360607475402026162618262990123929764621428826648858368890638034839681463903451507130866347496297748722360239940806478669751539141102732126057975867120159657895852979007569890043688702664998424888221528430436075541143707548389664652437719964844736256393524008575126447818775528004971419941249605470940706292627085186057392712258239676440416290006387248093924057708129439911160433309514590374784823367521967716578830142344980397351723123823955972873572217735169764678874158537369057304161466124083768033521362155870636435205064943130343100034902257576635455226841848869076130068751842438336237068638351216559944998575105990942176334467003511770188387632083253745281992400151835569295973908876942704287537919392467201105207382622306192631598507169059463963244618558975812411709516583913693053190744504695982183188889051121929283508500875931638113145745233798854944574491261397593146574425510575007799408738732864155729241229109581981846268994748459451863320995883536813636859634395225394672929321858067241918821013430150368484229785760513604153106801209552122305031597862667860412019338075802174224898103908410901037742230286120689709534369132897548654181032292806981708806302718988602951653074904213971903329991041574320109163927720775583992856499058005071776113880617530626602732920668243661766407145979594400858267275705437069768928137173076989040269660523577386938108386437037571987840916729200903930153041331667668490401337955274940969368938105924101557436683573138934812641753602774643367689541664568544348182382999372593735268375024107063175600647525892582859144696869756739244752715129174028952482039715522613261065325994924473048504907322176596305137467377114334943751550121424613059684713575419448381122779579426502060073097211700441671136342807691079842280919365782028414441253078673078197245922955942171053461423278945365727342458133272311711183180569650346129636041995403312626610595539423771724820354577623623742346936343598285235595072796951091444747125599709514879412763657733959186186741612110664097293427340810798902640244576780056376314517296508025369115333601484316694102706546663043080081277205774379151305290390100678854362300389419359435309713792259278726060657345789755115699068967645741868843687503789308804131700074350324)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [10304702135968403554446448228345435,252571818856393613757007678943158773342,2307781390870665064049204209247,301050276284162521898296929,297422908529473087269971554,31436548934595548849764,30992789678531565876379096182629989,279288873571240062810695270,252571494337902819915676777259990656616,4107749086650345066,2228535091960331296396007843435,1257898209957026416042617644652,4107678717906167406,275657519067782373536704111,2069081633325426739111019915499439328765558,3723878399124258614872790279799,3783299521305122723869572933241,1897312203586702273992843517812016679227533652889230331301287146571032603228513914,257528356446190115055904380,297423793973223808626894461,28272154980699751883674475837086450696114682617823987397932423004977800832,51428123456270911410382712169468083798388172770211840593405569,51427804697197680465462187186897883723620426930754076334270083,233350430385732287898363526,459410260377588336681723528,28485105777428551968397,84416119897857998064331911127477560975,25317301314020118657693230816811795762749374133349352026634926792484144140421712520849,28485069849815329580690,33208012896797813876371,27451998048305802028692,34831578539479455082133,2535602256193159359715667912342,372356974671531139325011607,372358007833314454061360792,259946208121448173377922713,309521760167592156693440154,461828407164722774384027291,28272734687024206133722121357506850934662507101315629915909791041954162332,454574852247034997724980893,1257898213499882300444222695071,2812717047605735539791866275488,231611125993116308695633620944597568285291683094282029586496398368019279947425,3723877190198438989235613902498,1267801728500530172937626363555,1881891329073755308344841184932,10385831759876785952599403114964645,30832313036568291407490450147157670,10304702164991035048625535794325159,32209664899880449968965264942966444,20203696703488673520364641367893677,85080896432375420562882314982115387054,85080896432375420562882314983457564335,85080734143377149040987331453011142320,253908023169185266345754480522927449777,83086648671658893655237433166733813426,18760793802758283043340046881282419452831251095127787464386266054670060823417339455157,1257898212762012445133373875896,231610021551924683139115056368175539484440421690216080002876728676856313587386,85080734004689179900673186410368116425,231611567206080701406909901685621294496243098896465020605459829834618392979148,1911606725720008985452592539506,1911606725424753013673392121716,3451281297297488173944664476698266672215982193390540665711651262998390,10884026937243897532069148304969246812118624121,2535602256193159370712932132734,252571494020926096347151612654274914176,2069065679019426581276604745335497091360642,343786037496150556181039638902489008490297629114630872206878557295025438238596,270821816563978181413218181,15659902110184014193032122834921387,3783299521305032704646066972594,9024387426292149115675112204876121785485342506050709399475,9024387426292149115675112204876121785485342490657546610612,15543196575153440951974140749153242182749640647057139106012732438681930571389768476630,2727453741462547541838817196585329154603092089942497421131787077485519907838666716,189495695853700492926229197439984306145224427813444507470052646669950859214457095431563263]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 26490633198254678729189570836957616600170681164010077346902497989402296517076256592198644245210600679719367436208375900382831453197629637646508361360184705977444960136465993162669230176797084083542181062379661074484628717308434462196111111947362490556676770598102996256537663417933167276502777749919528047829011854427013623112773814320191888489369303924259349496258179681435984638207191236944795541478886023165426239651994071450061402314350594385079957188822467986996795838050050313934084547059910583838406762205855254831407936256990927454454580409168228051697467845855834221313600975621974627610797464510781310011713350430003214995025661730440064260226552562273438705017984651304667940064246693426850780389003410778006171716194137042775349325828174475175455025485563996129219529165240166416745141104946338037332033266918828987704369358115260099731445399865870246623290597123108192718048860086852246022835883445912543023872448385557424241414785622995683862887223227548095985678206265983200315734706803305488408427910132564109051886782583377575360060446305509074967066305553896745987445081689021502592518698977772604340157263214616317207975216564851633425456773583017967000276593990872082265266536899245773231202810476186267741234973485008172877710482922880710964088754977631839759885146468738360672078891551833799534736845806319917965754042867007715131330687152106276876687520520841732613138920121455148170283641282051936044042099669418233495325912875719283535188459106468134808333440842364137072768827523729351858070556639532743756088847394133992037205190980763931799967916349120973572097804141379747753358225883805570101892381085730137487752666958154580221784796190103379731054011400507149143279649179448007989879098720780386679753290626589112993695911355904463532689080381925946900554575246503095189429969509233821236760415217163673670484821604892557659332638527805922038714797764113431718604736909750781127122330182704913485663919582721160236781888083331672054249869401057418764660780044037727033992426244252480731895171778071312925126256688273295852752087820045339038955795932714841377174424980569597438396566878862535436425549932046451350544253477480909550856888176538212379738045454359665269081561400782292103257336740357031499930792713017841228084665414767685608950631746258272227346815286483663653914375831080655049900803473828978405320830779637319224076629308458007327058147237482133919128336375981165862984795757184528872070588875685155594907124878183776391583191237763298160735199589890609684100711448034363011181906674311388566056651320298494416021403856626830131311337205804631678774705692851661291900264811718897411406373039594030727309412192216257737622751482477183415584247309657816912212533696785385600871998246230034433388122116593404173797483796125549632625556909578505934796430840500915902279365745155676403465131859935487852395541794269342938210723390491472497710259088225116702654614382524438757254973284987234338028913308084322012870940889991880861557086053754330376744027674815537267792695017197073752061798858720018985862243530405383120876363489084723077782798592566459558877052432031170568313579901597715102270316622909015716)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3525783811222792113367361431626,4468072241212074060,301058835699517911549028429,29856974723800044444341829394278478,34156845569445014835367112732190800,1267801731894731082500184090723,301051014171944261736048751,36602375751213432481973,29856974740725743986942751649835239,696982703330828668123036808334367241251077,421287938664849875624142157807346964839527520361263247717609416979,6277679483068732554074903029368541848689126223804357323030,22717170368644487167647482842392857,3109852884902137712962876287258,51428123456270180570344731039991514127594111243719731644901659,421299188236497717278666921565578917996621183320039215309519759646,22717259503954093552173531802118432,249913362983719222503246424401524435235,421296777559745040136709226120259431599935335362223933822012926244,207957673241447123949758758,1101550599175946048341196533011340173444645951165180199,28272909954654334748082490821276523551587014765932061719641000420387498280,180784176036588914836150370941794527533,83085918346412105287718057150018791731,3451282953649980819397649044676043114701744520616049439342002818689333,276871759909884330202278198,10385851615281973592885236000532791,299839283870492569139194178,276875449258699078823487811,2456268906358843221425735903576,259947093583189105867467100,11062411117433207725519447091063427819985873251,270821817014423907130976612,20122418451814353668154111840004453,70455412472758985807693058785398696298,309521760131525973862295916,28272950379757562329693849244450054490606873063657941306420929307605903725,224886768498103300341934457,299841055262329005497690494,210378477620868030871775616,127330170115426424636791117575871830516779366596718281476283272309077768259197642115819906,231610242556069385953703427443097491639891731052491314313393353222156079507855,8544942330641507590179671964970276635496658036406743534579679688542008986733683147972531190671763,27451853933117726173591,28272896387461023120954691758666037653172625786223189043431924254899087771,24340010752750362258767647353645470,16414981904565677483207019905462438765343058337,15416473547005324375427447540623784,3451243450692669786206060733869418833047518051560186054920484212877747,2535534550886844497896295672244,83085918475215905487503445102160292277,27451998048305802553783,15542781571782265028549374097916040633307926428519006437700418286528083872198279965113,2198814860496224853115282172353,24340010752750362510993420037794243,8296704865650477585250777702574867157137238472,301050276302181319259105739,275661652922010084656327118,82030447142061959141958234904991606832480343531204395718441770531507086811841850260521430500246465023]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 7863778041901405948384810555046602903049128144460481294146649908430045895836506597944642301264879693067858014570665610156237416979591432375863451790687770690631083294105388927642962173293518343684555267988247820869364681266753619888242008029322878060816047612615597916184617752779945290386037716039265744946232640847616378696446774784901309114965618381765060320324593604166344042043822317172012212831180789493115668237300555824155636965742316660989322981005591499095937680743670147885422036584505537422893412916347986006989456148790282429027227931892863639070657095388010546022585878916108870085332338155557202559961587967472448452276118245067181806683611089072312391495829583903647433753854977230515739621871247266242747616205628026286735958765867792288506591244195347107512686795565089887452755264992881821823219579036908204558716844985279800537042069914589864216865919156598630351955876689762123840451745050367593210841063482437384805178661566954811580017278168327930099991623766091541061254013464631757772657087038109994998289959889722951366880335217655264767161627247504289548423855362919908717863542186958455036310160338460319372013140206900345691478114499842938735173299981485112330523006538852604502832106552820931695000148879787876416858117251542692893726135052889000920836350830993930025190941616151532775474501583836417943069553857334048733787276742857712074111252157546046942273034926638764255017219443109054484330085967637849375213288845039230846190873141868220064602296865308178854806678376222317268477418049935806575846412999819216644109608368324216103240047386859502234280120590966090695419809325801273825900578146351483038936395962966194276701545690238387689622611494928783466428783892269022417630952381696996572823093794026371872257205249430105559265502178071911730623257613716338100500213354789934993929342429548734386016871245696950328280419464697028543652112089946048493423565080551362642624374153413047861976853590850739697837175546538693750149453699342662408967794392258338758167992662115755835813649683803891970714800101277084522551475122759232093197439867036748995773659560472658010675023066941120076036064096475308992330673834767228836751824392836115711217743395884894530545205922409457080088561913817709178413465835625890746330793053430314014303254168276322713974719310785903319462093068396202358912209706713144623974171525601971947990936486373017041276433104028081107480209732001222706163311665915995582196561094436945343711263825820760366241713178959119295285251396915057663437463971361711343207199152271080332537612962108212006001147488820716308917014141257321181580953538488295132649373549500329295416682890699800051903560932473813276236277378112648325676642973790527582550224187673976032721729065202465484634424242865369405577893719584919221574646433714534048893560084510607852006251513371887526194416978471039821752380598107635467859550785856694138293339693259148582315840712824059408296407590391219379497488276490998004474800593537546647736903427761244536089719176591922313493528296351414697448832243324156712906694780188780183097249524957338202478325224232165794965808564999476783259505)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [11062389291507245307325205761351788873428937259,1257898212318335824243342092863,2416730996874286876269943761473,6277679483068732554071579229182588207459749292102195784274,2535534550296548722723575605844,3783299521305122776650426034774,24339961177118580614634365438306903,3451190793542450184106858973078691350198926605385285699739641956969072,3451190793542450181108222141153233281341735652395880138319655900555889,162183016791570212783332261956053379698,699378208901155592199980883337446942212103155411737222302963509886,299840168900026493046499968,10385831787681637027841510403779201,3723878398533872699523302992514,3763492480676610742041685404291,10142324016896008946254645647944335,10304702164991035066639934303808144,24340010744287881575528233358895762,3763492480381246631096749009555,167502525319324692124102191981284436630,297423793991242609478183576,3723878398533656513543022619289,31731822944967077964443,379619974628471217819822748,1393966071762264652192001825802510364617377,85080734143383199721626390246577941155,187009079671651559715452274677302576444324171074709145934874525915021361590264461611182763,10385831803403870842890248682515119,231611678348533244359556668024579879058238598569946463977248549584384690137780,22717259500327315715027275579337397,3525789855851890149130914540215,29856974723799454148540266781780665,15542781571782265028549374097940566552658374906390219148991994185050738766401457302202,252571494337839955330280902384207964859,31073919316944844212372974356310716,23285474029140240721545706242747072,2971186667128732985183248460482,309521759789182032632654531,308304569089632041884658372,696982703249649497591336151901919766653637,253228318989209752806616308317693291211,2139393737577238715814478752460,279289906697023172663290574,1897367389840562083116472672945286552788617849758407379652928454321036673917299409,309521760167556972321352403,37783417923224175553237,10304702155317857622291826936687366,2535573241531253205581731506972,279290349400862145136536350,3451250036728366787308015771068436531896579807389422193826840787725122,3451250032710899071029863889117501988741870791669224878310835518090083,1043058414682442261412876063623816160865290741685269294585253650115728615030373630832627886971,51427534977982488069023115453207077631126086598584504163412943,51426750325299057082976161098472703498753602344466241878404049,1355848463355920025909220346250006740282323,3451282942802045495150706988479367088576517337500474796230201626766294,3451282942802045495150706988501153135751970446386537549908102490270696,28272909926673525145164508541223009186521126233302145867691568582634548220,15543196623099155095436243224340720061755388455876366944048724388897678425959395404799]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 140085298598912407786918203833512785136074687787983827771669261337316237905400135072269030501431692418935192985471632499200631259121709348656093170447559854679716988311460366206436607186121750791902577796973430210334653162508746813380858245824032665737534074916402174879483988620753225908361659901339116799664693884763355080706254172236458482704879355930124351898246426609295321674003524326678935542945471085649077027581778398210360599997810029087611965507689156917848795390230119633475116595010052347093653644559252710850959255851039360741898167344252385688025918411575602440723684685923268839202375941556541196728966961163923443123951937352914766902829426433748425498113962565704659448698098460895459531850195377075558033058858862865050646416394237534783493850594664476071049702710440555515297206679623276524721927848964074155872883077435821829154116026557813618881979434855875423089558286127673282278522933139320935418599804211178233555799351846937405783358208337093640726232837630038111060508695152707254013913986082649168076907343387344343516517503751224869360140387253229152959377420111921140576031249666074802105864909451809547055162207387793908212299659167371290560580793313271046505208771218460195875392506616140888291433426498226486832090788874773700768080547989441874240140877304700337935687772331585669888045118906698309180769718944755027597912967988598023191351588162341187145899149896505626038949522906750320017759754276449958776705875269996460972836398450365081485364529692730487139206494956577781376705387161455129360400293077827241585999941319635328320325000660563115055771806196755614963191440454174924665012947424930994371525154309029198730977220789635810452751134923413749194796590213447036502778267326390479617996242427846668241938493647166784332177217039831441671288385901683945361698176284112206934078862007807611320534214474244143530377046286875924492435569380950776111886493683861131390215520931243503944980057456493517976258426104259202093882665707201481195011851519214266571148251210532671139523094224084962656755327655741143061158075296116292238355778816371751286050966982386450779210058844381497758637560159180957735298292283819188863930581772462513599591330384005090968102506683822915951739721850218029046399995644351767460278178973639481791175657096042871505900735879223332326857916232532812190082046497081935660101938905672244306172027228290046619634294876105328805574566425861154654000114093800725730448810026271080654668454607596222545375650483152561075448763365728719558618292434339763947939568727807309745172244905263025226758311931546181882099680842583866779451473758224798576515010835682588361680482674407046855940092571536500265547415442687230627798773124345421513924548075954876154901375313641669245981545939589526321304560339190207269849845545203378693102942677710665515107388826875643538751879929411743758738888536665601084635954873135865369511876634954885465054029137360088502814847164206994817743079557212869058726377186661680092390526875192172639516733848005070249956665529285648797519284937433743841163217832)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [85080734143412216007620734373381942388,696981373615817339209939120385329359105142,2282725268539578736556862023522238951795946455020070275534022159109703820596423809,22717259485820206257954094181526658,369129250512924653082910299139057223988880748250376056328515367017707685719172,19960000754931576289883107172822209,6277679483068732554074238415340903770665692139736500448460,85080734143383199721572292067951684813,379621450331966111025310929,696982703574049205384822085774369082191064,2228553227175809090344280403161,281709381649680333206662362,2693854246192123169167184014558,3109858921119466405711731141878,6277679483068732554071578985506468456083560906153934433657,83086567542028948170751430060726693246,3109858920971676286937010711936,6277679483068732554071579229182588207459749263514893462913,2080058390325826637983610346104371633106341,277154422952923298767151708064971566504,10385831774383895787981550281207210,6277679483068732554071578985506468454902681055060371418567,459410260233473144847773128,51426750325299057082954375049268989582556712887197562130640375,10393198181420443821103855297348620728400063999]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4214588193383427209846612673286014124938610900483996197734203887694571986544833062938008709749657494832817967622135522500699249233199268645530454465981007402022453212408142964598319287479459615116541565869216121372181180323509767243121644924855746966749776419442746748888435964452913880600135871784146986000280847447044675417767803333261378639115159160375289033172699702455242481448442150750456165817055940109150827085714206215609491264150247625946013393766703906787467819693707839764406827799511569996428637738036541975418124124606292225531442252303019794686502843436993608571723052562530120960532033407840566585018196688156993177221493611443571911092704014785870623283344290687728802968411601089167901721253799508921838794105277168389521441626110972626518610717859533157195888790500354352214227582576622271264241798123756575662215457049440682605294156691294523222892104622074048015184696615757455115551797871298789161235243021416012294073066808396471770756053503819487722362794586627609652282671864422954978196292037615892001529387122956548489940707678546404714512827270481336455055751512604668928353328548219733810369550343966750216454125460199918936686992913902045310638503782254956599035166251961956133801316235316203279365734355720452196524192975943373702582864117936695953194783408139756837497380911919223917067752553723089455514663448995507816457392741511448191214284733147630255845132808109971947640438275155247058152649037752011037739305804191655327271329831320980129588789614970692598927638519951044081831666880993035791696290907530239352620015040062194898928148555920864927222879514195043403558664473483319678049383423525130467081530602145227872610091458872816764504856676446085481306046343538957462906795481933659786079365843599392291654977169949955076207583652473097119902946612433039770931806164038282492944863353100288364321330159257977553939596860534078176204872974953954446428084708483635036327504645211688699026751519385446697974684749196918761995566774976583325930831890007381430622166889764425199491264989507541228311432042574572064461200891355296935643932088764617257553672317761890971541067987332062558894829952718440970205201006700287246878937896973337133711882000704407883603653704053791473372996363766124761562888975643173072504786193153553727335042179872924090385644197317177920649587190261605024571334308707391498955132050615412642888487108218294820834589712032160782506944460832344079074175243472727779344035494207497507299700129314540246380328411620187042234168200121125720746600840293664756804464766438422654268799705780052197426802307582393093026614689051532589485965348211273567362338575492707569948482384257205735530224194473096682260683141887995128262281173687840184872507133877928097867612939389155328851748711495994565070855453881945717043556486220922528762453654842901314417419517848612752445320942703676257339573090682601415466047135549792988258627094857786633313862384)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [766318296273038641854440794129207575061239284954803790,421287938664849875624142125138245654819030010652715955676372709088,3451261551242800319472158750883438869147575478868187919899857806864097,30107896884559181426402,217631442927400348351377124,421287938664849875624142125138246222954279880127997796780847574757,51426750325299057083003383687826537032155700841735970423221990,51426750325299057083003388341098186879059993298874340589088487,421296777976658656136062337823141608140461960261552711104684011240,421296375212187865999281805580836234449027158238841587589496876777,421295170008654671756575110993653793796420538036520318010963963626,421287938664849875989606737448442436991897315794014292775994830572,659898754236128921961225596580546821487659636618001133956864552688,673062790694698570298465350041005625527521523543069772863653424881,421298986952403397789360709346846983956499787009983379128011632373,421295170008654671756575149107272730935205819743832060959424163575,3451250032710899071030229353778822816544093713874590531640737190031097,51426750325299057127637545845383843254623913806484513349349114,231605493601892367430767030982912192244956491561524847270161746222243417042683,3451259912970077216601833987304599633090891405489759367571098066398973,28272734687024206133722121357506823704097541864536153652530505318820392702,653316736006844097792605719850317419467728694926480357367223070463,51427633057697103485910056368942796283035266265020095175503616,653316736006844097792605719850317419467728695812104232283538599681,28272896387461023120954691758487599020488660968604187803335153412587040514,28272154980699751883638553586781273467401591351439954855053513748497182485,671417286137377364256310380858448275022538796680384144257233891094,645089213220238067581830873937530666942815022830246866443656146711,659898754236128921961225596580546821487659645620949085213793627930,651671231449522891750450750667760068962745966883149062645887184667,646734717777559273623985843120088017447797759286248323055841357596,377257187873424867655235988152202900689085932572762935746461421737556770205470,81960117936691572785194138288384799197087255580258032447041311,25560134925548334791558163555164735626079675031810277655006842587223563543143384690464,28272154980699751883638553586781273467401915909612530242190924217988558625,231605493601892367430767030982912192288517291369095678207801208518657792716579,28272154980699751883638553586781273467401915909575053541782870713572962084,28272154980699751883638553586781273467401916028471705616646601253762019111,28272154980699751883638553586781273467402159417386949436619571653111623464,1450496941616790133738247206620087378873522542694481411060220521997945037411301802763998080809,359164673930094212120303021744595370474630406210444890959417702318512533548842,28272154980699751883638553586781273472719395948785989953019802261787914028,28272154980699751883638553586781273467401915602565923799008562541006073645,231605493601892367430767030982912192244945860171596275604240125507646492127022,231605493601892367430767030983277656922614200508448745140271908163032204488496,2786652440900378819040242950280049092238011525194483189804472119864821475839881010,15542781571782265028549374097940566552658241118271191337306656194415004983350153326388,45059722963003497690784948625373196287705169464157233438539433925384515381,297424236713100378507423542,231605493601892367430767030982912192244953837162460908573049368260481989226295,231605493601892367430767030982912192288517291855823963289609176130235841556301,3109834742898240070094595469139,309513494891214673652789076,301050276248127121098682198,85080896432399606900838214405924564826,245252951054120384636087392799660191580,51426750325299057083019717241682239932369219981461845621780388,15543189197934966487104688457260958584898691276847831795295974447163984303676753620909,77103905656923706592079835640368345009,231605493601892367430767030982912192244956493995562550094191731788322269441971,231605493601892367430767030982912192244956495131595365345599466404760554450868,3783299521305050683868794793909,19797889998264751588655474400473014,3451274715279258889120861678316554530256041338260177107824440991723447,1897349296553367015794765044783133436251503928156401466347817376325947110040973243,507767588382171459822727100,318456517557600237166703847327478527869959859746540031277491345702370793009086,421295371390864626283388225211788255251120360968689923239235727295,421295371390864626283388225211788255251103436007215318430789840832,421295371390864626283388225211788255320455883501047750296159039425,421295371390864626283388225211788255251115525265411464722536902594,421295371390864626283388225211788255251125196671968381755934552003,3451281304730214188695324079610264055676765720380425268595839164395460,34683500108955326230469,34683752310534458978246,34093276356190658506695,30256281531265033842632,34093528557769791254473,32322316867520503623626,31879811257309774589899,34093060229597429739468,276876482852898336198143949,280504588657459513487667150,421287938664849875624142163251864835574542935775256966625900801999,28272909931614056284850391861161009078749773325935615438418492926911754192,10385831787681637027841506108288977,34156647478486546852598143961935826,84415876746694950045612314105944190932,4152253074679863378254343885641426735302859842741000239591442021789655,165507384894864844945265943631678058456,2223439718850072844499993973499808391581763125720991165200463359557525030954774489,9168609846400750492813478274314205,28272653782499025047668712906530486863672540998627188855522049144153616350,10884048715315380482054882604492439297197518818,3763492480380958365525487562723,153552027870888401300795364,28272154980699751883656516904966944901255953521244866780680366274389127142,391745004664210628965324378733456721587907286861205374621466814085941837737983]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 248970592437414101269896873136623913583026197632948804835150070578874216266758089255128430504037383724894182453642030953756941573289930425656122870163773605138746866000256053547668214249364259506095551364169067861537097638235278793809222615916554790739238327557325854741702475864280553434105613454353102862996988226833219115381539506653257915503182490768404649584958105968931753526561183330931348235633809911399725218947059776199206054903634944058026290433849692144496448485160031285336872559615956686131941291166197418336724771761087216510984502445914559514825760637588495127702145445199499012550740960298808909161925593321685990206949862676945442218742448727241160831498396214970821619348692743712841409316026509353083108804649837133210052844545070578514069646245787692153836212065645567125035881528022258830576203852570527685745369774125229076288055500673273003912020928503378031694305771262127495658793915808961859866022640838893318814021050561811903403246765098118360248936122601150135489076164213797571885533613257663630178790071133641048236369333024914014528416556890828654486103591269526940358774788430440076761329309746592369057967391643585361880902120193515370698204516656086933972461470365671546295834825013902048738600650581886331533103366567771720047051527140014295367565743883232582644896811154646684456837491377181672644243658419939362327728115675474983146713750398376689148957189206893753166988962656318651541296053196696878218884131215553638526223097782261630423158503579566986069934352930210802172627472043940790542793131119393691760501812015502838962678309309585852599293221841028155495851619974897042376707383304612069364192722230852223112948436792922704110668635094500239272992279052535592175139563092113650002970458219681445475279084747223373409970273296955743216543599212630364261847449496914673753682396645506774995801124548096512214580737485743430093626188750952134814635929790277591811967239607746691681685177533400182957077038764974942475335535512818973379578860668555808381691622292891488243637132437523292095717349279443473786349005634893812657336862773138662756017325681233264125992337068722031792860732676459203628830394526362629106897440873327100743948759252537002031028827760472831930426089121908836155481999548067269719388918764622208210294681474644595843738691311376184486585886834227718396079416956076811512288840433070169860363474014282500023176790660362227505003380826927640442817926712622443333574373625479872780335555561349484177653960545165896431313144317209555658487649890646007193232951682919341671483301342967254985782652184429844988034187118174290784172003107512517354280437789405125457406347846824522138773747282373662092468066898023227678973657062392942387109790134412537604457872341336237893609527054509546655227589159258082580619470110453294843400823211767801394069041990179742526001492727069693465584701770844086564183863764252840552596814396773789557273028305600403086963885944475598260972238857384826403898088178866245319012986715352419468080090822099466517621506225618803835037699761523080677750387133529983254926984953359106146701424905458720963594884900854486814756591847358581256997229144226136612724803805578088424561136040205792144285701376944425396655352698036104520029870597)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421287938664849875623562240404276339036385038158178262269519507459,231609579853631879858329649772250031187721330844315878731221445733465671512073,421287938664849875623562273091988950348654650885095215076081578137,3451231932160768537763399604582665541203394024692365274966452895395997,4120019211990674147220067954975,28272438088114740633259156856159879359869091787752687788308124484158533933,28272505502790949525749497903092319551961930425458366930441546013321638191,34387865828215995052342,309521759789248006552531266,421287938664849875623562273089994296919937801684497681554265256307,45059722963003497690784948625373196287705169464164487436557281838161113462,463037037692317032371892599,170161386622325797869040726342818673032,3451282942802045495150706408627324819555856030552782855243548312121847,28272154980699751883638555780327287032775724821703926115104608012746011130,3451282942802045495150706408627324819068939544735818340263146564792828,309521759789182032632656381,3109856511974690390243164533246,2129490217410943999158027858431]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 822907309584749440690443253836524630389189493375806439389888613929033557253690507383286047337610553905150789717577897722498174998067335842711672173140950311213440445128063932934730582046148418181795598762268989432195924179192168068832029720255273866764202657029525651612980039330257527643949382973530439777957590650596125752109653086828868946062188880576190786223695673651976138558385454467014967099660096633101890881628476338279905832047036095912301436049196139011039531580338682411719089560991339457591123218727611620285737451397278433788399078278396379361175582840916156787679705605953882530727330626354245320399628443616281003385096725359787781796796044901772271490305101920685555183959498631183683458221451419137037692665299529845715739570376481016908142203938938307838819552861519898330244219327034856912728686592085418296951235459844432980533639554602917456521458686085119998074614255084039875674397468414319039048311538442970310398261372708660433091966372897958464698231427492344596330656824959298618359554428085439380174103264351901215659704556971913364413990703425781583995615251931845415652471281968913861646128826415798098751470309570823242359351072251038070508231257801424667067489042525951550629051014086661538422750475638279714156359548215288733894150247656036882607927598078308552381186743311875572282321392667630816709810861788174530987768925548840413721488609777769685528726183514583739961363665741922535952070958489242182016305634369642142269535291504149576106354220181299211381392655321111668733144034936422745583622976477122197503024215703456277455111850668004354420205456015141937690798724067107603610349334495066531117885791907528060917370372298112140541550670414813411498689060840694455699072825549949336804656332395084193840238519468510395646141001877486150005157491857606639058708146542165203806242729791488133134777201775447244253688699449803084359433459005654327644084694769746530267270786481905542461283738486438511151068765674077496346614569980818673086620204275107981377140208240718872512271422597021812141030394796497947683791521110912890544612840282150490453908204483763397629981153988237531095449149542461769003733805799942299220913784991896803345481131200964124544055318683337848243120307679036147643469758105891984040985295437836095314788356400103578183979230217032171010129067267466241176250622079563560866931438867355762054322453685141463263320397753100352352448915064292948009366691420532686408958246844567924136889377021227899958560115793967522575268877094790148296089136368101533325267399168030660447967391531386855160377048235339151924714102661525194341433943548310034776440749135456361518823643211679899127631533230957179794265239329574241444422163106218999476198391147047951935512206173029225684762145394451219774974876843988169452638363578807851505227542477529931108852331598169872918421915365840025236798371472638114143873513021771757)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2129490217410944005755097625088,309521759915375184396988987,84415876746694950044855696171990299197,51426750325299057083025166412581126940721649273749973754622526,51426750325299057082954379039305944448234594932189654097507085,13203641920893782702312004390577990345501225747,2816295215745131765068677122442273196648448641933744630291017500317166968653361940,3783299521305122719464814523158,170161387176930189171688992230809023257,3451241805188112464999652534365085801253547162867340912337538966795037,51427657640486404575608914210423371002331076923453783491392288,36454819997761696740131,149212513704507774911643223818144168070770153968612117192035229919461184598304957498209061,51428123617904954463193597971797460430620168620573472290943785,6277841117842625402947151747297984538238118305786124743467,421296174957978443015355897884474560156189812686463525225621271341,24339961197672090489566136931365678,28272424588394347984761281530035365908247150330222320727406628810764759855,291385806531778500171707187,421298986486509786858479523149634852123163797146015085043007632183,309521759915375186545488699,28272465061226046966840827658540990704135390367280433947755351726265119548,1043085771042529613916534461303843548316211441769900498497272787186121425315459010991483695973,1043085771042529613916534461303843548316211441769588239061836327073991868169630959223249482602,15543181782716801785584948269910208078665510477936708724602138227558504653296929518444,1125538959511611326650268266549694169756102935771231087,90621130479770155527147270782692023897279420838777,1897361964515874692639432075147603763740439015478449298072302873844444989831951274,231611457344365503878711156032294131842197235717201319440895619423433367925680,11630795000117722764369153786826998688857883429234954834985203675451595439142713792960317732203419874243368615972895140810743669089514428,21156353382741547708327037073092495794709258129764984118635518214535596117909550688183176158414853744150002353976352799896575]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 64622685516782804876460004527238271204428909905837930429235116025765699519743164958662455728296246542271252354433252489713183062607816858134372971773494981864743196860108864827308688917598201819041662644252057007590095571532817753135485689308624081610119275394021498247391391717440654372810377951294566265398401039910314154331857241788974832261099489854117155087385430735680490929619872555781798540044737335678831445126279759392775780251876444180727917908105552899674342179760927948032297168825439779002034677055246339544122520889374854133035788363238839412799757699752427952008171680194089931414872404964855742647543636531351924455685717803252642994317126825987112032748407023398663484083368688194501047611451524708118710012163984262332848445035452083588260634174139087635055973758042265842235313500972326985423039010146104045639644455251943251282377665440099812697717461722158983218613380272286453444452430768289081740358431774023468199482445270830548331538013854795775613413775446873657334775802594441110363830240780832788301260573429115787777892559916454534948899604623542656869316437700521344251537698007692011149392018654640905526891865737990167445376383715975140685973662993148104152244988576863986061590440254751038226557393695127225153722731382968903500021879110224728214376228123217803776952400882673700485880735439746935577521549581204224823773301828775994231957939909497512932927538395925536353012214208577479450406267264989381088769201003362173283769797044016880272992787992782303430812172964268864956929534314289582855639565631885665414424238425650479489456741829402309446545405879281497419854236756840765116851147501376242050168909140583784521557113956769202157211882636253868926236554280528293096384067214915507671144258799863584116709839343555136411120511983334912095103221614919087698498901793259002582042457458635490043712323409354909049703927937387902020053651545962559937855232603712326015585557108513848025337105252149772862328556483154369207623895875921188841174660228132211210321806963206856817090450680292101679670197223736701429123841125373490965319464787759402145074921659932916095143603984971018029070535534288770490675998886225572425514445501550424066086501047616367847790482488894490428303199636213943419177663698768362745546765661102227605551606338957920726626256103475834295177130503018350511355109139970714426062098356907600403167743641325541159140996033719030592459663974621979544220308941494785713285196193415799840608329934519657157493412684957208618148632409656768697835351201827001851388412695547177931798550868124491139744752271160877321649469321734705011812335495033703835857272638034912293692306762831013284243827484838686054452341072751587385838495588302463089258730457423857168415646105400501599514550833113885313768605810330856520658046490144238274236330769992722368217671557534498225327127651336232226050250423542338576802628913592867822441815834926943016854368723510332379704324473530106904)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [421287938664849875624142125138245654947775774738395504265881629795,421287938664849875624142125134257971019842149005382329679907402853,3451282953047354520899252424111317556427849327628671025194698552554607,3109815400085126236027799712881,231605493601892367430767030982912192244945859603688806701993353637123456414835,3644650234838872595242509939829,421299188261089490795696702825025281730893420922292918788329223287,2816342263238412145496236206732520661095683812780365147433651069923907309434483834,1897312203586702273992843517815010565510055530565212120196360436167340844967933056,696981374102783342633197795423546388788353,253228319048638126180440218127293559942,51427657640483846724725242114209755976789987603603969689957512,6277679483068732554071579229182588207459749296500242298257,421299188334685194986873821629069442343478305286554215765301441939,277154422952948692408208216586257216921,421294166408043714634255354924762263920542345142352444648334472602,32470161148235592414620,2535573237251068084749324563869,270825949229275392853554590,51428123564032907984948518229620984733073439303791056807441825,51428123564037292489860510938375595787571588152850024605070756,28558900526093807769041019041920421,3451282953649956191713575507060965569316317589117991207195575149573542,3451282953449015436260174191287336761082078314583036583098333772297641,85080734143383199721572292067683251626,297423793991242603572082091,421299188261113437500024369669340049106877477219569981243045885356,231611678267650116362661046132155445587635350843287241922818066299556824266162,231612230515225620054830915769652178125266809032568842101828916445312732542387,421295371660634732424521181996388209297687696000683554880657208756,421291956132566153776024027067474701540385253294951796250172634550,6277679483068732554078890713326157021145317767287426430394,276876482798848541182440891,25560134925548334791558163555164735626079675031812271902460495577856917289774615279049,187012236975479653679433599116901330062258511375684151161832495344833937288245192923166155,85080734083962072817891212690069272015,51427240738838641818362316632103845803884259867804816173348308,34388838684908397442525,421295170008654671756619794162453145682437673066284543838228755941,421299187353765319232264036679610240265107552974242623274680759785,421299188334577431894083808509154083292205997692441208988439066092,736405378759781879891054118000988559320369501997577713,421291956132566153776024097850195191890481449878520864570411496946,51426750325299057082954375051297250364478029830152875928204787,2109704938332592719011907384820,10304702155311216668300309454009847,3451251679621649786593198728211145309759556263515034391870932507342330,2248734769240925425824443930062742910580222,1267801728500530117955602396671]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 242097684304655038192992217737041967757383644399493392176079923828283842629201207360953365289476269380966630440888715512454752774795072937313173125344615998508766951111366068320695258768344222164206409448717875579748328075161571162287757392492155197069462876477488277998032664486350597409817172030192205154450506895654440312433128322411922335559804430713744823932108675943318166565658688842236029459791956122964101572320156116107754548788456013379312724844924450190529902659576298170843706678730779761595254551214910054124017155323907649317353850777457558342459082281602799280739268018677849577072853969845963604718322005084674196983651799917211672961736268648601634009553361898424545314681066570177552441866147771047803519002649937009860143962484487884350820138393892825554965959745703758438939094651141263313523506770659624839354816097601011393378118917785586085956874926933684334698397569916267003122770826469628068494111737914122586198505524652568089125488086700190840025970722286706153132445479160436822610328741383097382063681060556645843708444142941711061975257548764236181533781588883259912058649906140720748325231104838206764070839679680646005533462599275458626260304049385510539880442581019432504577631856669010136359468465276207495608088441158988083144495945340666681783747491019655080990388693370877411004848430485982506065490931006549140940175986325753398185237736489591574024596653357434932627820621234719351624189167266345043854669110154186475064685396722315788653543988938378898123311646994322628001956966896810364482634443407885216621589334206577490518935430741985763589061734761418833475234361519183213474900516230345037705973758191488523444484422225189780492467246032072921716657868988562681081066814564833125221897931532854268631413873988427142129858297378284593988939630494677490863358600740632586248693957270314243823317194602961634096255166333629352572638388020717055158952347695642088688695538870604462068829661381785632836626105345722653769726034799197847474888195256264986752750892049188655059422504885981878695804892834775167664839613211646468673067041613792801584751399379980591730371371556037133541513615104788246836463512242383689138535619784592238784838189531315471584388770282755880047277378594178673114060492607585047510537772472988269109788173694904047288257736203583230842739887004291418849454782179066965385460949731615146285137502454087584669897872735883707483506490466851383354580070482045690548960644273528578286517939632550221282475371532800343541036221652398434029652197608387164383749400602173237092441630440984048135385859721949643965190481664926871185622630609029896344075208125755433019541580451198273368459625394308191593366334595667006413181150735555469318708816704314755801877425519913881777790270378313814576775060815106429378752883479648522380317805173713900342959512710537195185328405264550148054871577684505224977076844218113654695027619696174955676549438422572391347895498859971535508618018259837017336460597791358631971706972589761)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [85080734083962077393206224299293128203,15543159560588317939004576971985347318604532498583440921128782474014884185586222937619,85080896432389933723465926091082086108,15543159560588318060335859523532191115053646928425830771151089392914289150209819588318,46051902816580184039945799334985705650523185217704438747909644990215534305,25560520338613287668020727573670442854831425556831640435382491980594008136451317741283,84416120056309486946716135049552246617,28272909926679350908594117641900287426478628451111951412025349294798059359,6277679483068732554071579148052949792853067561125865764763,3451190793542450181112972289116174852288099472149364695156362912380828,28272694240523995547750722098722374285916764896719986792008289042327058333,164844069446611613178221938290722387870,22717259485820206257980483534895007,24340129601038615233457583826253729,28272249348741413289159524925885803383000724289607934668641760953571915687,29856974740725743968921741038106542,696981373372537377202736574239068621420470,33832327020623619624602995055179705,177065286580060864404058224288488207380522727757983867661666926001664895039596200502835143,18422125197013582177206058525826018613738780619,51428123552052978840728763994053425758907033958647777679292367,3451190793542450181108221873391831769386066218087195570622543069886434,81852388515195545716626307837277174995665455855589,51428123456270180570344731039991484381974024261532593905645542,127329866573411109740899656638893226604967181279491065183628597302359798489117519948724223]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 66858756805445002461560657370014611288730586686532176139689553202943773903943573333422878626206389041109302352078854721463637767557919062620164280920288826253641054275465488506834929004758131938599523453037880618927309008351588329801691098211004394285218964407109100457237552084080376390202738727227103548081710918723336933075783092870892003858901187327202578381897729775340564744551586994789886925974841131744627490988338246074339568899393027248447527859959447706251210354386103777234313208393193693166096908768180246142488031074505978559551110744188805374282996791310307237012074634040034582931239756658201120640127835195865628426083077383718288190184740384856709634634121845782920259516825760007324735740030352403508312450024322299666872560836393742604236273865560650027144995852587834889111835795574813124692714850176110889594571530190457805678506564770850345159907959771979648788340988976067725993686372263888254074649310935092475016059773996869077168505866772863530005569854866271402852711136556390386762805962859417396615242628408707944002391142378293544997921496559178132655901982077908786178192710997313291980956115882258924586431675959288805043976624760702694733343094592342293923726264283513325788646832327671729665560930048581617851423279135211138621583745340725864586819268693890691355367942188763046291094263498670061752640599998324139860244244718880613910428182678736430790686419268025542406818880191127105669324128896409170491877257237480696132237197369116407606345966396648052234344316595010949534426720729480214232359880973918379866395050867495682237241936352569900933578496936447342299052352807532335131063160636971668654216420305184027295770629483385220192029864010457804555232464510837011342391071366529540858227797772235147766410721702535350209116830308327824335370662495944454619941163753005974997446549645501712254252839510612561857293189374720782931419638579307842177423846636642613152222863631151897992446016480746878295986341174508004485855670155243483825815255436318223306602022294735591457789463811925962372397513535061137618525923745780374326646522965957741077897188770699471252393881625459668795186683505725989503491858381252733988981247717016733332200358968219689073929314845355381043130303205054213615798340945540184469602039313953951085102291947679379729857852225427560652293302429461553517470004578981717156440472476387909083327225836834029160559292298498428932787524245008955604977419685551402197934162345701483757877752662236908359157856369663912457986894994556818170096384580759351366630128771785234617927003199119200472079834564209287685198669559901903261360528010872781162622798084502285691287267994563819339978890256921265082912883974431308912793800964301978783884367275537948757767098727618141947631962757449823625875685072163664066641802252603074305922232511878048085898654652673446031534248587675685967010327346893356130725585826834406621755195516946286280969825059829055862)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [33832327020620519869034866661996550,15700944332681862506530246789213440168111814688,6277847101595481026653409550780210495846438508487865448528,380875690662090998762222581433724397809500620243106421658238019809978925103201,3451202313078785801899356070054417363866435584223995986823926736926819,28272640305819312057481557213424166890281768195425200170174063550395234433,766318296273038641854440794129207575061239285223962755,28272572868101017313277155754306522099202619439318348329927764652594215044,2773102964577607827139104389257,2179035628555872946535811692682,421287938664849875623562240403611562660339652149181118694911031436,5621570168039573247063696207883997271792381008020561298530244756420749,34092880057020468803730,3451279659025059370083120128935366601088973391262115857855455393921172,1257898212319074416781253982358,10385831793732464303963423733233816,2786699488393659199467802034570296556685246696705880003656724455883779957741729946,6277679483068732554071578985506468454902068578708410513565,51426750325299057082954375049268989582557746012965278283905182,6277679483068732554071578985506468454901996507917011761311,6277679483068732554071578985506468454902645136217737181344,6277679483068732554071578985506468454902068605096689580193,6277679483068732554071578985506468454902681173810849167522,63078595916648437047576083703376138617451369502508927297697955,6277679483068732554071578985506468454902681055061445884068,6277679483068732554071578985506468454901672231151654975653,6277679483068732554071578985506468454902572968669315184807,3451190793542450181108221873386385921557168640591491676045587382188201,3451190793542450181108221873386385921557168640591048738004039243544746,421287938664849875623562240403611562739601669751537084923921741995,28272154980699751883638553586825885854810898124826431581188747335029405869,76737569292849854389682761488276020738890095634196615618541742,5149771101364437050657023443861153735003730980626840176681400860063919,421287938664849875623562240403611562739601670341580665116192323760,42187706804498607184098866175168082051673278105964779653481399155472382129,28272154980699751883638553586781273472719639416951165217268600431468001458,28272154980699751883638553586825885854810898124826431286040822361245759671,231605493601892367430767030983277656922610877438578162576226811761893357566137,28272154980699751883638553586781273469396325989033054944247050583256217786,579269030927389825895632106635236727892965552173498499701616326843,51426750325299057082954375049268989582560992639915654095222982,3451243455313254247448364359150144986867328511405642590152108207421725,3451190793542450181108221873391831769386145480099337636266773176039738,21614518655252530325182778571804517096292105315023230101413446178723747098858070391114,3451190793542450181112606913674156408032589146454723674376765608737236,421287938664849875624097523641864795902415667291836386031514335703,28272896387461023120954692123862997464177107517023110577546718292218919414,12750215679067614496556698684763138000195757920532405003137320636003121414695589923609903289514495]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 15231368531230295053963551007784493153719044359781642034480017056155408206125091931150693333373808269958820547497122225033579839816034963364531803315083233258715375692238948975186187697900331487024471376760276181093560474019404366363204111373940555896140612440092842403222596328535290313388233938115261539410616703956759207610377912217894712227520458787827141506771595251290441280604038971859600183215917941030836584253892809031529592272027209858383422822126379743476485456570353559600317648520642566066878648405702327199105691430893851633300410945667433665392701230134541984413168080267561846988687057701914107954046254680261391179591346705092551981804150060378547420321127775560531074230993241021600663660428199984054127206944575018034683956996910325290927401129334477610580778655454821207422703310968412653839741143493519560002476690532006050136919423915069047094555467449811075797694005515292054908733260760470492283119389846181444929095115131101177261744912451340270322194367145620517022136742886642872097651831960642549959687769108975346142870342883146235068939880608841887764446270066356895566088798278604477826130800173875134680636937874195374957708275303127461997602642308526722298776115827305047769818232866528207081012622723411331540411464319039804669524326232088327116009008188019656698369816602687133954031939990081402905565336457378748598081844044278812082462873374373554094987877433551890242143511973243465489735862006814023466875320893292959899804275393413066457497737936077102762569353327389021113079173694058954467305898226355589007848320956923868619452573605942170756808047247919325940909816472893623301927769210834375651366171483828598609554041327648314117982569791683327746271328736542876831097551288576603048968685531558708766876198847655305762030034535275796052480154025661367495676803006097762588922128632797569713677860778357736846702459529069923263662700862362374605921795991501958001996093307339127447218346986393159942452398007498533092923175956647396113401370859503510690674497805538457228417557630729076307187424010242314345050152301892315632598606622005434841599961723129429611294710200889722118103629277418653297447916422951730817728355281833174074367464770407500595215492867489016776723386188997358988995151606395648979372970845156897871397230314919394458424987094956996285574844119794018151911715325301883822784307716289370125746715818654257485646843301958769775702900316759419056820307045230575085061233380335470402138085432866394162205594615103536403168470980617613404455073910345571988055152595001812517710651520727926777542980251976631471897098993534842995826970745566778889355525576917061451577290035624889998055030367279773917534672587128069419158134721841076355759407630976565794860655919477620041490765316310129295182782409768323099657546842194401802105683073263811971045700784249750535937406355742411361611023992110187675589238102138907207548128996158141326194169922833984740615999421567167312060917918633961870904755221965534814380108668842322362626433833816675987010110809549076304890194007210841036045549545459646008849338000)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [679644808923983394467085226771235027547463357964332147705769802344,231608916935483533830366441975961155755363125017698354302667612384230747191918,766318296273038641854440794129207575061263477432564559,83767923236482936845178845642268617030864670829949035293358936,6277679483068732554071578985506468454901996540905581886313,766329988509155632093893182184953141150032320300760030,189998847563714938875349238798064431853119367440319315420378522268200758511484057523502051,231611567623968102672290455526572003225393563403176414828811180390175216679927,45941474965541517064866813947660163725145745848469416544210662503935294463]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 825659259381821124363995744531794020438333318905057339537796449421936736073239213928420540526545906750937675246888340416668065975571091993592421552073118775961388352330965513426488670634542125557931061280015097363191497972592831291664540267877108426553321204839411800151213110138438669010394013439463374829040026178375054700696268602574821102802223330776486410161772463733828746970482730457156673500335698531066007332103291330270802029533218526743367434435313719335805840112844759639872513958646871357051026751595629328957796945879670682925004374587213938483358102042209370095558553736175770392827521961663645529736297668738868533262539013787448467940110254802037564096821057599708607788336134907432675893363717761837991584483588599201366742430953539665716201718488161374882084100679935414858994087347230103769046575334602375894609942931403790072205055044104237457994714921239757718193953419720161836584582636027009248301813509508005397548744824857401010965031997193514368096281190207221749952936785664848292969693856621847775294916823685467253484116994332550205556777325054219192836980227143493984957383268317463472565446080859749573644904357631416370529684266389313284771702139414419814128764619374110645994397791152047341524353637334866658272715883420439065854983136428358011517071235398187463311101330372967971497585635532762329902610465561403542928809247447594900508461325230593578248283107303862231222626019084963920099117287154481595860708924229072005799930529591584255784236777370016121194968365182019564473114306174527350366730334144235278697225673837639062055923264248217582210784388930682335748305117183706398107236865233544583679311992359944532024671495959273901106780305756350342485070381591737326750691601002173173626776954424942169411053454641878444079404814714724710961629287599650250808708255696022002882796499815542061425325780627571315594604728891218318414231365414158563618275672606485086319086393867725152463706050339199385716603478369778511939757130752881654055563069977354181173648650640739614835527962137824632522947546954512854935405880765483476057539370855851514521003529592378391796228902108590584740198303692039340203448107943393037908583823403888455515727067662479360977510370140723120060719259089349421266346176139381288003178346013220920070478398123799714021930291577077049847218611566056571992150732599998656918783683495192080901393386415631952012254491418083545180091539505500898085690017770364331678585510381326556261861930551553227493743454988367197670373484909768455791606663152842416860078381239113755373309666657730712516751951504622736021816823600748159768771146835117506011064822242217658226399269378046051024329404909499375150803424246155998525238674918246721892112013442408330140316008605848066970642739868719073587795232779990576224861074688732767357629474705200787186620934398085323674844870006174030942731866749029488582048769330660096)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93544713900517412335747167252100534065092686167179]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 140 s22 15360 (Replay.Compact.unpack 140 15360 155769070540183488978756659243986898081924824632903984978046871350541863605684244288788796659273683391391232186659091229127717798729477387447467567896979839960219908407567132071053370387758540728956197258393454713465371332680619350887368186220357838329898753178801331303758493280031636115614197725767285745343885784672778056108104745801869261876859942419027375926275477700248912156898255127481792650848840276464499706190708007384260033442178101082564503083846282892721259922522669130844907410087203284471380181205897505059984317649335216649888329134253227700255409661298228430033787830281452647705447145943668312961994559236739247798103495865280333364181563874335317578120313219211783550826088454330563854385785401863135833539459538434040546258272)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436627847391101043935740116693411549370622328242401720664064 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15499
  rw [show get s23 15499 = 115792089237316195436627847391101043935740116693411549370622328242401720664064 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H4 := by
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
  have bit11 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436627847391101043935740116693411549370622328242401720664064 : Nat).testBit i → i=29 ∨ i=41 ∨ i=113 ∨ i=125 ∨ i=127 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436627847391101043935740116693411549370622328242401720664064 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436627847391101043935740116693411549370622328242401720664064 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436627847391101043935740116693411549370622328242401720664064 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=113 ∨ i.val=125 ∨ i.val=127 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
