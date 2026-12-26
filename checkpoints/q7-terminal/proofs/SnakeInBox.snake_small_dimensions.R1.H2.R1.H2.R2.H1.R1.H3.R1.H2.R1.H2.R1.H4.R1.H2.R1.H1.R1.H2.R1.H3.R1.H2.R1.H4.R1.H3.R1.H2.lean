import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275158531) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 37933755179011) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (leaf 78582687194285503361908741))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 7231862348606289805445)))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 92919001325701) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261243017) (leaf 7379454313395251101828)) (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41233498071043)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517))))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493)))) (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))))) (.fork (.fork (.fork (leaf 88520417992845) (leaf 114908697059469)) (.fork (leaf 88520417992841) (.fork (leaf 114908697043081) (leaf 114910844559497)))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (.fork (leaf 116008477155459) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629)))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (.fork (leaf 46731190509573) (leaf 99516071190675)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (leaf 117110136316053))) (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 30238247673875) (.fork (leaf 30238650343447) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 30238650327059) (leaf 47832446984211)) (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523)))) (.fork (.fork (leaf 118207768879251) (leaf 118208171548823)) (.fork (leaf 7896026202252887867526) (.fork (leaf 1253401) (leaf 48929945346069)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (.fork (leaf 101715094462613) (leaf 101715094462601)))) (.fork (.fork (leaf 119307280507017) (leaf 101715631349909)) (.fork (leaf 101715631349897) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))))) (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (leaf 17044376608787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (.fork (leaf 50029725442067) (leaf 50031738724379)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 6862900449933387776138) (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818))))) (.fork (.fork (.fork (leaf 8043618171440365453450) (leaf 51129237069845)) (.fork (leaf 51131384569883) (.fork (leaf 51129505521685) (leaf 85835946946058649289785356)))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 52229017165847)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 52228882882575) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 105014166282395)) (.fork (leaf 122606352326811) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (.fork (leaf 1318945) (leaf 18144022470681)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342749213) (leaf 53328528793629)) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 8265006124671624773776)))))) (.fork (.fork (.fork (.fork (leaf 8265006124671490523280) (leaf 1335331)) (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 23642117529603)))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 98417364983939) (.fork (leaf 124805644050563) (leaf 94019452690563))))) (.fork (.fork (.fork (leaf 98417499201667) (leaf 124805778268291)) (.fork (leaf 98417767637123) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (leaf 1351717) (leaf 55528088969251)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528088969221)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517145063587) (leaf 99517413499043)) (.fork (leaf 125905692565667) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (.fork (leaf 1368103) (leaf 25841275035683)))) (.fork (.fork (leaf 30239321546787) (leaf 30239724216359)) (.fork (leaf 56628540153895) (.fork (leaf 30239724199971) (leaf 56628540137507)))))) (.fork (.fork (.fork (.fork (leaf 56628540203047) (leaf 88859811120685952352403462)) (.fork (leaf 96218610196643) (leaf 127005338443943))) (.fork (.fork (leaf 127005338427555) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707362447494) (.fork (leaf 1384489) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 128105521225897) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (.fork (leaf 129204227498147) (leaf 129205167038635)))) (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)))))) (.fork (.fork (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 59926403964965)))) (.fork (.fork (leaf 59926403964941) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 97318390292645) (.fork (leaf 130304007577771) (leaf 103915460059301)))) (.fork (.fork (leaf 95119232770189) (leaf 130303739125925)) (.fork (leaf 103915460059277) (.fork (leaf 130303739125901) (leaf 97318390243469)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103915460010125) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 26941189349415) (leaf 61026184060971))))) (.fork (.fork (.fork (leaf 61026184060967) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 105015240155307) (leaf 131403519221931)) (.fork (leaf 131403519221927) (.fork (leaf 131404458762415) (leaf 105015105904807)))))) (.fork (.fork (.fork (.fork (leaf 131403384971407) (leaf 131404458746023)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 35737416622121) (.fork (leaf 62125695688745) (leaf 35737416622097)))) (.fork (.fork (leaf 62126769446959) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 35737416572945)) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (.fork (leaf 97318524493969) (leaf 132503030849705))))) (.fork (.fork (.fork (leaf 132503030849681) (leaf 97318390276241)) (.fork (leaf 132503030833297) (.fork (leaf 132503030800529) (leaf 8855301943827363070096)))) (.fork (.fork (leaf 1466419) (leaf 63225878470707)) (.fork (leaf 63225610002467) (.fork (leaf 63225610002451) (leaf 63225878437923)))))) (.fork (.fork (.fork (.fork (leaf 63225878437907) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213598883)))) (.fork (.fork (leaf 133603213598867) (leaf 101716973740197)) (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 103916265447589))))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 103915996881045) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (.fork (leaf 9002857885867424645268) (leaf 93694038668630720082395158)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033))))) (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 66524279021593) (leaf 101716973658265)) (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136901614182553)))))) (.fork (.fork (.fork (.fork (leaf 9150449853405433495704) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178124557991190806554) (.fork (leaf 105016045559979) (leaf 105016045559963))))) (.fork (.fork (.fork (leaf 103916399583387) (leaf 105015911276715)) (.fork (leaf 105015911211163) (.fork (leaf 102816351084699) (leaf 7010609527555859234970)))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738222026797)) (.fork (leaf 35738222026781) (leaf 33539064438813))) (.fork (.fork (leaf 35738221912093) (leaf 103916399665325)) (.fork (leaf 139100906021045) (.fork (leaf 139100905971885) (leaf 9298023808194401632412))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 34638576148527)) (.fork (leaf 34638576148511) (.fork (leaf 69823216705591) (leaf 34638576082975)))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 69823216672799))))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 105015911243935)) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 140200551768223)))) (.fork (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574)) (.fork (leaf 9371810785588483047582) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))))) (.fork (.fork (.fork (.fork (leaf 8412670170696942895236) (leaf 70)) (.fork (leaf 198) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (.fork (leaf 13490512007) (leaf 14430101703))))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 48933703852103)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 48933166964745) (leaf 57729259986953))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107132035271))))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (leaf 6107537483) (leaf 7181393995)) (.fork (leaf 6107521035) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))))) (.fork (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 14698537163) (leaf 15772278987)))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 42336231399437)) (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 59928551710733)))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 121509793849541) (.fork (leaf 112713566560397) (leaf 121509793849485)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (.fork (leaf 114912858300615) (leaf 122609439695047))))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 53331750395977) (leaf 62127843418185)))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361)))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553901283135817486237712)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072))))) (.fork (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076821) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))))) (.fork (.fork (.fork (leaf 119311307530437) (leaf 121510330785989)) (.fork (leaf 121510330785941) (.fork (leaf 117112149942421) (leaf 121510599237829)))) (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))))) (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 65426915254343)))) (.fork (.fork (leaf 48934106488855) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 119311441748167) (leaf 122610110881991))))) (.fork (.fork (.fork (leaf 135804250415303) (leaf 118211661586583)) (.fork (leaf 135804653068487) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 53332287332425)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 9150593986187843141784))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 52232909840411) (.fork (leaf 122610379350219) (leaf 121510733439179))))) (.fork (.fork (.fork (leaf 138003542139083) (leaf 121510733373595)) (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235)))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555816989) (.fork (leaf 51133398294557) (leaf 53332555767837)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 51132995575837)) (.fork (leaf 105181121531399715726983244) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 69825498701855) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)))))) (.fork (.fork (.fork (.fork (leaf 123710025195679) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612375) (leaf 122610245099679)))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332555800657) (.fork (leaf 53332287299617) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212113) (leaf 141302345490653)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025179345) (leaf 141302345490649)) (.fork (leaf 141302345490641) (leaf 123709890961617))) (.fork (.fork (leaf 141302345474257) (leaf 141302345474209)) (.fork (leaf 141302345441489) (.fork (leaf 141302345441441) (leaf 8302034753247350751392))))) (.fork (.fork (.fork (leaf 1859683) (leaf 63229100073059)) (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019)))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (.fork (leaf 133606435217571) (leaf 8634112179769926238370)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 59930430971941)) (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 125909316706469) (.fork (leaf 134706081079461) (leaf 130307497435301))))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))) (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808136231)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))) (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 135805189808295))))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 57731273498665) (.fork (leaf 66528037642343) (leaf 62129454243881)))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738601) (leaf 57731139051561)))))) (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 132506789404901)))) (.fork (.fork (leaf 136904835916005) (leaf 128108608659625)) (.fork (leaf 136905372803303) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 136904835670185)) (.fork (leaf 9150666052579048063144) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930564976683))) (.fork (.fork (leaf 67627415068747) (leaf 61030076604459)) (.fork (leaf 131407546245323) (.fork (leaf 138004616011979) (leaf 130307900137643))))) (.fork (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (.fork (leaf 59930565189677) (leaf 62129722662989)))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 59930162339885) (leaf 110016824881924623630630988))) (.fork (.fork (leaf 132507057873125) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725))))) (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167084)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503))))) (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 132507192090799) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 131407411994799) (.fork (leaf 140203773485231) (leaf 140203773452463)))))) (.fork (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 141303419363565) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (.fork (leaf 141303419314385) (leaf 141303419314353)))) (.fork (.fork (leaf 141303419117745) (leaf 8892402629997261095088)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291)))))) (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))))) (.fork (.fork (.fork (leaf 2007157) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 64329148571733) (leaf 139104933028083)))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576229) (leaf 139104664576213)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 66528440377399))))) (.fork (.fork (.fork (leaf 69826975260775) (leaf 69826975260759)) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791)))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 140204310421735) (leaf 140204310421719)))))) (.fork (.fork (.fork (.fork (leaf 9372063017957162926262) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 141303956300009) (leaf 141303956299993))))) (.fork (.fork (.fork (leaf 141303956299961) (leaf 141303956185305)) (.fork (leaf 141303956185273) (.fork (leaf 141303956054201) (leaf 9187586568371679461560)))) (.fork (.fork (leaf 2056315) (leaf 69827243696235)) (.fork (leaf 69827243696219) (.fork (leaf 69827243696187) (leaf 67627683504187)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 9372081034554964132026)) (.fork (leaf 141304224768237) (.fork (leaf 141304224768221) (leaf 141304224768189)))) (.fork (.fork (leaf 141304224719069) (leaf 141304224653533)) (.fork (leaf 141304224653501) (.fork (leaf 141304224522429) (leaf 9335178535360133824700)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (.fork (leaf 141304358985919) (leaf 141304358953199))))) (.fork (.fork (.fork (leaf 141304358953151) (leaf 9408965512754617893054)) (.fork (leaf 141304359002361) (.fork (leaf 141304359002353) (leaf 141304359002337)))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (.fork (leaf 141304224751857) (leaf 141304224751841)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 141304224686305) (leaf 141303956250849)) (.fork (leaf 9482770506747171700928) (leaf 9482770504547611443392))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3490053) (.fork (leaf 3514795) (leaf 3547567)))))) (.fork (.fork (.fork (.fork (leaf 3383707) (leaf 3211535)) (.fork (leaf 3244303) (.fork (leaf 3293455) (leaf 3326223)))) (.fork (.fork (leaf 3457297) (leaf 3211543)) (.fork (leaf 3227927) (.fork (leaf 3277079) (leaf 3326231))))) (.fork (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3391773)))) (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3359007) (.fork (leaf 3490079) (leaf 3227943)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3326247) (leaf 3375401)) (.fork (leaf 3408169) (leaf 3424553))) (.fork (.fork (leaf 3457321) (leaf 3195179)) (.fork (leaf 3244331) (.fork (leaf 3309867) (leaf 3326251))))) (.fork (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (.fork (leaf 3522861) (leaf 3359023)))) (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3506487) (leaf 3522871)))))) (.fork (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3506491))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))))) (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205)))) (.fork (.fork (leaf 3227973) (leaf 3260741)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443))) (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3244369))))) (.fork (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (.fork (leaf 3490135) (leaf 3178845)))) (.fork (.fork (leaf 3162463) (leaf 3211615)) (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3293535)))))) (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (.fork (leaf 3440993) (leaf 3473761)))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (.fork (leaf 3539301) (leaf 3195245))))) (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (.fork (leaf 3285391) (leaf 3309935)))) (.fork (.fork (leaf 3342703) (leaf 3375473)) (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3539313)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3416479) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (.fork (leaf 3539327) (leaf 67)))))) (.fork (.fork (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10604306462) (leaf 11543085063))))) (.fork (.fork (.fork (leaf 11543830572) (leaf 11678048302)) (.fork (leaf 12214255623) (.fork (leaf 12214919222) (leaf 1695751)))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14228185172) (.fork (leaf 15033491552) (leaf 15301640199)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16912449543))) (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (.fork (leaf 9664815120) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11543863340)) (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 647179) (leaf 1695755)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301959780) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016))))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 9664323600)))) (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 125353990062096) (.fork (leaf 131951059927056) (leaf 138548129792016)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (.fork (leaf 100065759117336) (leaf 10201194520)) (.fork (leaf 13892780056) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 94568603549726)))) (.fork (.fork (leaf 95668115193886) (leaf 100066161770526)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926)))))) (.fork (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (leaf 95669054717996) (leaf 100067101294636)) (.fork (leaf 11543371820) (.fork (leaf 13892943916) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (leaf 100067235512366) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 139649654702126))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966))))) (.fork (.fork (.fork (leaf 131953610063926) (leaf 138550679928886)) (.fork (leaf 139650191573046) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943)))))) (.fork (.fork (.fork (.fork (leaf 16107823216) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326)))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 5, 15] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 15] (by decide)),⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 0 [12, 29, 45] (by decide)),⟨(m.upC 13 0 [15, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 10, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 0 [19, 26, 50] (by decide)),⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 17] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 5] (by decide)),⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 16, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [24, 27, 17] (by decide))⟩,⟨(m.upC 25 1 [24, 29, 17] (by decide)),⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 27 1 [26, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 24, 20] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 37, 1] (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.upC 36 0 [44, 4] (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 35, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 9] (by decide)),⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),⟨(m.upC 47 0 [43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 45, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 43, 39] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 63] (by decide)),⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 60, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [63, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 63, 51] (by decide)),(m.upC 59 1 [58, 63, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 63, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.upC 61 1 [60, 63, 53] (by decide)),⟨(m.upC 61 1 [60, 63, 45] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩,⟨(m.upC 61 1 [63, 53, 29] (by decide)),⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 30] (by decide)),(m.upC 62 1 [63, 58, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 59] (by decide)),⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 47] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 1 4 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 4 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 18 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 0 (by decide))⟩,⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 4 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 3 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 42 4 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.bitC 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 26 0 (by decide))⟩,⟨(m.pairC 21 0 38 0 (by decide)),⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100638208,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,28589718409227,46181904453644,151735020720141,46182978195470,81367350284303,151736094461968,81369497767953,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,50583172648989,59379265671198,59379802542111,332092513292320,340888606314529,393665164447778,464033908625443,340889143185444,464034445496357,393666775060518,464035519238183,85771840229416,94567933251625,94568470122538,367281180872747,376077273894956,393669459939373,499222576205870,376077810765871,393669996810288,499223113076785,393671070552114,499224186818611,55572729909,57720213558,62015180855,53959954488,57720410169,62015377466,62015639611,57718050876,62013018173,178140481753151,195732667797568,160547220000833,195734815412290,178140479787075,230921334984772,195732665831493,230917037920326,459649822396487,477242008440904,512426380529737,442056560644170,512428528144459,512430675628108,512426378563661,24430153806,28725579855,24427991120,398961164933269543421546578,55572861011,58794086484,63089053781,55033827414,58794152023,63089119320,63089512537,63086891098,34536232497912903700572,178141555495005,169343313154142,239718501879903,204529832726624,239714204815457,459650896138338,486040249208931,486039175204964,450852653797477,486039173369958,521223545458791,21745864809,25503961195,29798928493,21206896751,56109797489,59867893875,64162861173,55570829431,32174977212080062009464,208931102888057,261707661021306,195736424386683,208930563919996,477245766996093,490440443531390,543217001664639,472846644777088,543218612277377,543216462696578,208932176760963,208931637792900,490441517404293,486042933760134,552014168559751,486042931925128,490440978436233,481642737930378,552013629591691,34536448719079703908492,244119770468493,230925091967118,244119231500431,512434434576528,525629111111825,543221297156242,512434432610451,525628574109844,508035312357525,543222907768982,525628572143767,543220758188184,244120844341401,239722258862234,270509660278939,244120305373340,525630184984733,552018464051358,521231599505567,525629647851680,552019000922273,525629646016674,516831405510819,552017925083300,31947657381,33021399206,31409672359,31408623784,33021464745,31947067562,31946543275,31945494700,33020809389,33020285102,33019236527,26576785584,22281818289,66311590066,67385331891,65774129332,65773605045,65772556470,67385397431,66311000248,66310475961,66309427386,67384742075,67384217788,67383169213,60941766846,60940718271,56645750976,302267762492004626020765889,266113224184002,266113223659715,257312835670212,556419732115653,547622564827334,547622564303047,547622563254472,556418657849545,556418657325258,556418656276683,538822176313548,538822175264973,538817880297678,279308438048975,266113761120464,266113760596177,266113759547602,279307900653779,279307900129492,279307899080917,261711418069206,261707123101911,560817778692312,547623101763801,547623101239514,560817241297115,560817240772828,279308974526685,279308974002398,279308972953823,270508584964320,270504289997025,560818852565218,556420268658915,556420268134628,556420267086053,560818315170022,560818314645735,560818313597160,552017925607657,552013630640362,4107749085576597740,30507002302834934255472677865918701,379611858025047785011482863,25962752060549764190518612958613745,25962752060549764298613802255945971,25962752060549764190503218990452981,3723878398533908715133967536375,35421856170492501987577,290175846307156131593326843,33945864616760112255230,33946116849130403926273,35421892403824187412740,374793864665728548109259016,295012731564574974149792010,2525699939344351588941450088716,25962752021863400147132925538177293,25962752021863252519119547878773006,218841106616742743149580561,25962752079892577304352679485509907,295005647204103767823323414,218841991844292096164040987,30506011840789485172599468301488412,311907879299243541086212382,23909610725211147211039,2416152865,4026765603,6174249252,10469216549,36780085543,38390698281,40538181931,44833149229,3490025775,4026896689,7248122163,11543089461,37853958455,38390829369,41612054843,45907022141,129757137703230,120959970414911,120959969890624,129756063437121,129756062912834,411265941475651,398071264547140,398071264022853,411265404080454,411265403556167,391706724319651455163306312,33650680691584670011721,31289353326164871090506,33650536567599693697355,33650680682787769553228,394124871286943072905269581,33945864629959086248270,191337842970959,200133935993168,186939257491793,472847183614290,481643276636499,468448598135124,481643813507413,472846644646230,481642737668439,235322603573592,222127925072217,508035851194714,516831944216923,503637265715548,516832481087837,508035312226654,516831405248863,25962752060549764190503219527389537,2525699939344351588937154498914,25962752060549764262585005237047652,2357267556681259372349974155621,229719520423821942130184550,2476167837747515523381427868007,2525699946428766109927489311080,162184964318841223402590282531223572843,110874169708,86178107757,26714110299565811962223,2476177510334501902959958921589,1388520223527758552319241626039027769741710,220047817025446136090661263,37635807919851809477019,763345969816034519142784738250745407939199055402570146,379619974628471217820340645,93181881081063554290827707446968378520659747344810,305892768649057683332469164,1039012693554289784778052406037941124517972914411503741964914046505574267219907303196695892479]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 862567806824213772218141086098594659331328160703533161917999445448343554734904412714401740421917879892494044621290674142466217968517396845911278806943502302178069387557909728150943251128941924443635925725941872774984890129607571452514553344215604124698728693914215910985659217492081119640998197724196051481733096707160717707482208459891341899404726205145374251718620205739577378614445003033299897838856105282009598949982734692419887669965071960714746479447619471751660715277360177348748876033524623832821214297778270672925905716878289044759481608670975079691758001053862880640179249286020009339621974414611872080976765928200582819133610980299620221982580245326530438307285462809881968520115280044463014449277061278372147688475552364050134115883820298411231205313315865370397979151911334008068292166642847450757122244500312876190929113611196854491523015033937353676770980017307018403572571850743191654891038344897614314193687043110968363838811952968729693431398018212257622640654150574892726165566280033048638494825621342196793515676113904103353509823717284588694860191980000590805512555263906521484343877391001638268112192339624962411625535855675099123745224758169673927406068698686488936547292969768136666360558261421098502376457316516136536778361599493613017270220325897676997077252474917510951677164844689054045990957456644940379032285807029635782781992303117546511144674489652939008553296651228188297922963225589429236059688143655054356220637654417542499876782540374877897654196000460329999902898600987095907923555793979291315572119524650193760922881650919880395458541267444622901303533491114054349208455570120390292346492325487681140124013321710828214097104287077698358272909249303627950136312377292811946041257474915491708480257549464900780969870590571102492247134239336681656481902336771679909115142437270077545621200872412558095344380212131444205932606573550806177459526398542138612747993010596659381519714691229599412453186166187821445589561764765926348354545807139891233053777338394746548577451461761714337316309200995868337796892390518219692927839015605432196823643155150640290076836547482460551858498587544520366924171941538733892938240223615028799898683380806590474242317145453814691115628844477083559373067278877438200026414642255079662452180311441108703078755496689748956827915814854018125587625448305357262948448530222181189726310291152803596355701835128861918044245279622336492168536008495834777157066882691772330517914682265604937468954154138057925659232953361281986132561526982656783943608860487549676085748712958074397435052135055186204509033718812068506334963608050950550355339373814080587980103119142668246322097966320101500115768004125076292084720565678261689314639018970319049484569806622244179084495469946041958271811507558698325055170336298512504414863797317028483940960831912319299711194532733161003950403089939198566469587633469658644908715210784308898904785700620797417903715620585552538961168647886096757847792767607589219030882396143154986937627273742397207571221907790697774040334148781109605193189639538915747510568821503177032719018411031136883343473024263019604706055496422176164080449244308132476905901891291934761310748851957886513235554364444578705471674747691140494080841581203329067629992771601913125481826785168528694562701323681043408670535804195360932865007597183255826065816710217870443641937635779061903030358812643754818656377597557911850579407946320757552115184804997585559993813321954620293209719614360140468301769709568016572664708275446399858392163226108624732422669902180791543870083025108951001666664034906767693901557342618769795503636384526473791131313791540462748011578326333727075468803400490393989642826487741573649943754619840696315115142167354786168571128529742900517235128105673688217644099114005049399330947803207000045295265194963399106359073696510488966533518835544273995881240009233477661823727656042565947514053305480017696685091415143797881425578499111797394875148095327116023817748545019068299842698251660687457033237106349467214493021364902122759973421543279941074933239893912570380346446756274241538)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [257527913381994995692802629,2079954478262363281442927645300,2079965361398734984301899256437,1328614574915491289172224089132743803474551,276870726549865660946780793,3179184782133857213496648733308,51629088920237831557654929626503426872623266706647600392475487,19797899952565706490440786109404011,3109892780192054758674024436588,124345623709291474856374116521839833990587733715062533319749101597732887449087203236811660,3464769505385684315212578455472808801309074799574022946427840184095666,1047162329186429231875982936297596906113969891975403157368253988830593707522543882074751374335]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5284150801309854517580222607344380919930734089564638873393130602707191709999508537876584198645515942917806041099158306733789450644836643584486152671535646618455714840323296022344044097049678210633832272757790895251079939507096902517850629926872807007055939202249664508968108290974458969305551357036590155637714546575902817717001493108101476915965620098884013724982877988218052629182447099531998814880199570518034847042487396903898352883945126708038665175892591372738749017850610622521427917861120390954302060492398613478183644280789399566654128002990299848215747466437662309527491212058018658256645670648732267720374712978687448140493911032650778748539367279838795983934680688102547595328928426090058485425895090386452960526409730215241939384367441620663056478142417331574359540957425951948686593772351356574541797628622906006007909241940837483137621908444538352445728319097434274229158593817039536306275806730679390324989447677471028388901333421333825045269084173254457774354829564342219414768451631611637808453763514049985170529921279627371839787904902759739484672265997450085526293701206203131257822399373140934077455835432792442480022102717072229367583718857868017492782454512979074294721363303047857575441998806436789303826695259508322884201360511536563642961677415613677607789322552608061331907109372965834332414760775245363761560852289222755948441467994016893307699067046277209917310457172955920451616968453780981680145222289088187436893686662817934055254848182377054040067987661813795899485670703904585169614720226274916880375716933884843772620212182688168050044904938185454577775833701425022737060372267788800154740998329063268862426275131017722568519719936598816344567929969484930814755286323333948284231339407477605056932790986459114355149505157835639088598797580512554010419910599378192840256134631663796836925942314065230567529711519795708301498481732085401944710313852554326562539454945008033285308581889994628995261485294167553369440728737333152156010717271780766248763828015000543497113080443463013602364952242898059667293246216178244190990023094526922674018554499519761191576599400090365176337464510364395523084196641196025190996204983770715100502654819846326380888298432475488478774983510800487394946257381008201884526701775074332491365886026424811706328446037102890748218494300757595389825506299090984920526361157211333083003018340506286228890726895769582669366628955229068230950372958172523944517314999911789337041280823115412074804025215008932810503763886403801284252401400627204497885746345569047237174712804746548540639469052210024637971627385832922023373234125445170341437407181362417508351188688549864224213138700732811390363179040577217749684479587542388275599602606962799248371167673305305737889180279346671127964)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [51629088899279897141644037593555155930304113102412117376406572,310730390442951855835976750,111947912239,110876398641,1399406601705811616492400286812954677154870,20203726429766389912307142815323196,295012141304800008190694461,29856974723800339790458176694391870,28558900489821163078034899138745407,461828554846805744978695233,473913975381508598435877954,2476177510334555939557612819523,494455678061052546466845765,24339961177118580614623374885426247,23041778044314926414897535674815561,158197117715687752731464747466059224140,2367220645020199975997378335821,273243506387217992029410382,2060145022143449308805405742159,696982703006230876627884922821027457635412,116243076181,3733781910583041524623104545879,301056917940763964056212569,291385511383846930658563163,36750364204313751000157,461828554846805749273662559,295010370147117758516139105,20852832866560408377498278493197410,278084965896596592349353060,19797493857452180194914308276294758,291386101679666085457368168,126291426936989628764777006963582243947,102823138413,84567364719,116242748528,2525699947904559654834552149105,113023685746,110874039411,101210362996,1709784646780773366659653855012440492938358,113021523063,110337496184,696979375635865440794415236090395668845690,478750269027835068952155259,484784271504135513069196413,3723878398533872666537954612350,3819501137640592512,3070237586602510439716137669761,101211739267,3119751561396466806824579044484,2198811231504886504404969624709,162185370026511246986551563982979011718,113022506119,27747218134252147840137,3783299521305122794240196154507,67797605706495997883648211980384343184,664302963572076130396118206641637491348629,3070244840157428127491185906838,24015571433298488652639064568370328,85080896402656397139494066357909394588,302266581756288517379789981,105505789086,3723878399419406515649801622687,111948764320,301056475002715806500066466,37192671763905632933030,3783299521305122734857978090665,241929556506479473904538696812158293162,284130628156466261864092843,25151445801896717317554086385226924,3525797111177821447951515522221,102820975791,284125610047548079492994225,3723878399419406515654096590002,1881880445346907620353327535283,46773449806549502104435078530350984275945695024312,281711300074929634634568892,1733320387077744279796490441918,297430878405763610013013183,3169281252668854067275066938560,2525699946428766109927489213633,2525699946428766116524558980290,10304078169458791172989369094706371,1822452069906183584195434550468,1733320387077744297390018794693,114094806214,101209904327,302266581756288516842919112,555392668548685884668290331002590109766858,25962752060549764298607202233390284,36602664210315653420238,24339961175909654795021939850646736,25475914766626949163754738743678162,25151356598886822673028004585444563,3070237586602492414317411734741,23041728504950476403144989771961559,3109780340941191454815375234264,25151356598886822673028006196384985,25962752079892577412450068074894557,308312391481982579375969502,86177977567,2050233034920795848607724901601,301058836456188620449813731,70456386216624323759461067773664433383,30506011840789780536712606355068136,4090301387899555467252321817834,23041728506159402222755218484401387,111946929388,86177125613,115170383086,94768239855,3179184777706134175467579643120,25963356212772719576015554510886129,461828554846790351815906547,3367340786149004507199608329460,24177890131257704209623073411110135,30992789678531565930422283925427448,30992789678531565930457468298040570,116242420987,101210494204,479948568225676996370371838,4288379048182891887777912722687,3733781910583041524623105070336,70452816175774495827795735522111001859,101210690820,479958604479581744309409030,70457359891139638563532955323616924937,110873777418,86177715467,268405146651463656569279757,14006076773995675188055228005373995211708667150,18287738184345493657373514145228260084519867668,149813151374939005244719935179436677557074437510433,115168023842,2198831785457429222151651530019,3733781910583005487027845076260,3080120554292272171703679980837,24015403004544226530929624579446055,25475914766627096899847914417198379,301058836672297609680688428,3783299521304960605267365434670,101209511215,250275686990227881483048243,25151445798269497118827035401426229,2416735828444972180940004955446,114097165623,115168154936,3119720129029576518541408605498,37635771961429442106684,2047375332365407694500056957029573159163197,51629137984032342718041774469910558111530160424364651892872603,162182611182995848227038402708078106020,401544696118566869675182711327948265465597111280046628612397241851,272038859977999495234590206,696978715322273227601225813210044405650943]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 20217777749913801267211040648613752390832753587213829949036451748880789925320173051362587685585401324496690011445297733727562678488048971267432831453810294867870708046460056779801137430866371565828453878005410627922925485416656119315891792916115507616290498244253292365837271393547949627821951489508881736178686274859561086221442040863664614808878677033705916453534111236919146735640186117618967765959132474977062672311201791089504804462814299553481376476757038909610797697738955132606232142678714257302472856752360858704054166471330499962422534716085588793523227049310215141658518335344033342813878606142272361859547317998549571242084804612148672415771994283789687938745518045401280131281856489953556210803085056026186902012323329717339889704855184962842951638828785265698233275110270413737749690615245399632763781145589039939985914418604634486205127731695131294953190874778682243949521629614118717871587256947864509064446040837291867969580887897128778849113286533561154332849232478701223075749603082301079607976837196825722911120223073636682940118989641462885722166262884513095243349077542004867657153710586274341248989654041863656442200467633359852778962055189868533363459959595178272364169592334368180834683070815329462949192749804875939780990606260082711127329386701873694895325265581305912151477193737993473502093680118653801753570045210455347176754639325459459016010549211737068804074769155828335798916193836820083755441477931767418035018919429690162523039438161230670247584100863516121909209314079583720816350886583559030315182356560692281936951989249832923164044296259762437147776796296041390581478195828972030624563522378088239369234396090427123843358713512697526294144221298699424291608337691070908504934584565343124763145592190052388191796042175223766754412662179312842974538997728727136252344525569550836228327069442103775324648913906026969212389592184178760073540913693351167492711920261522823229872165744882283694004985063212895503599323671743947392027883023182983345044345227460273860573551607274369086955736784767266300656532170641392258855657018629542085986485228716923487674028657835494486433912747105468871346062210802267473260263763450952689467164619590039158215589101969887642442453383441912391820067718471165453270834899117386022785051281454337042885741288685878748558835580771465030365211157352535107748515433138123255736496347212973557587469566150605889232570220869283717173105233944217971814396040197816487410416154577153511053002780002273269688894110592301293343086027814485641059813721475402496738460081194019361843313364849707225862800130850198142794648606831648932942587634316298648447769830569302246701200174601987888543562307656038077095258011801917017924905774577269822870525340582898760310955647185809569852994969948797238662618286206099011398927557039558901628594628855623657648339664897556188524851827545803342529142894367805496707827865538186953836399550358697703401886287566174942997929118988663745807557814820194554081154206278009843508063886751623349173039919959571970278607753405645754695659268456146486693787794108057081778075549031255293996205428618745774658484876558889026768507981945177165505138934632547070107192480866622637905626002085961365089323704853670216940608618576739363444981431729651072079429614593860726236458645631598426394736252772033724140077331534340453012137039646124)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696978715322154381730676957859766565606912,195868859424670205243168330,227305210955793596409878091,30506011848043778176222966059931212,276870283918123871910336077,18287738194980615648417573404996962608015545942,3723878398533908723922275440216,3723878398533908688737902827098,25151356598886822673028008880936539,25151356598887265412911171535935068,268405146651490075718424157,25475914766626949163759140548286046,250275687062285475521107554,250275686990192692815468137,3783299521305122776637540636270,3783299521305122741453168023151,115169990256,25475914764209097614608468057953906,24015403004544226548948421135439475,23041728506161468258095874416711284,30506011840789780536692826153064053,37635645825446913349239,30506011840789780536677421714019961,3367345621852282965716307154554,1742383309149202565949890904577083706742400,116931594957993920716819726552248642145456959166087,18287738204281398575428935275923534063506331281,253892933046530587658666959617190631058,102821303955,696982703330828645146361929322973008729751,696979375635865440794415236090395400509081,2080014525801965732134944946546010033034917,31289353326164871648934,30507002302834934255441881071326894,25962752089563983969367094224262832,3109780340941191465814249510578,22717170333585490824875045145941683,2050237874164552062214156883636,30551087140883816683191,30506011840789780536712618435155640,111947454137,3179160593728676871368181159611,162184964378319173067663356096038966972,113021064893,86177519294,374776154674522877107836608,3070166259093691429063660082881,30551086949545167263426,162184395995423261096632822604761339587,3109852885197285618142229108420,67798417171261757632956485501488142024,127895220370994013727906730510039206600894300591819,20852783334452464924625881526834896,257527470516024240295745233,30551213305450962228949,1127136169375556797986338208127519114270446,2476177510334501825987165656824,3723878398533818651929728489211,114094020374,113020540695,110873253656,25962752060549764298607203038304025,4209161771756280120060958349084,2505867511273465499942878844702,3793203032468739777818263033647,3179184781248251330974113830705,19148892559434654433037549033101196,302259497341767517918795661,30551086949543556978574,51627960871803744648703069485732041285145813434832137587955621,696982703249461283558143469057504709679014,109799774119,2416709232076886589510595155882,251480184924657298249783211,30551086949543556978604,461828554846790343225612205,30506011840789780320504639868671918,249905248999743834722719675996886046641,2416716485041508486718147041202,249922448552422044946299815446302037942,137589783731901662199349991453471184833,37339633152170875230147,3070233959825105641224507955140,30551086949545167787973,20122260008790461174800590100404168,696967412583903376551116235834102146799562,3464749754911401890594199268552031828241555163054047430515028294277087,24015571418791378817272311907096545,51627960871803744648686726625252196251163175235128598394214371,3723878399419406482655862364132,51627960871805936945804103073268833231053240099829601444730858,37931100017186930825195,2118532225218794918287363400369374548285218977681347436033017963485221203092129872379538177479851253219097467775052687525682214017023]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8062534502932794791001809585111632780033329405031451367586602390297215237851306767412560099393518887662057139653450557307425370401869953192348852628809789336649057822387702136040204745014483421704511442248886243315078526359069506595612812869158258840879915968282626599446464770909015593011982716354701734746465633677382901472396964805637517028566804197174881671507091936760194748344338147110871366217927860138348264074430977731027850902884140625787068830416380696779491682290927640603694979404214626806423345544554630332008388256506038042170045449956594777169915818510307165717514321815944739688407032893322157894424519357196603034067063894575574026866120177661579916552075511815392812088294690292427213658447399931729121633032321464890945145034981695295647040757900396980611417115558318535998436059058246768542901810286692197488751649781729363200197788840710144414788460938974033457284703916487862817768057268053364986421205724349817290013714711269466281780679334107037494961068960625306556339991383118596490460607358984042056303496417287376636642850988439299742320492255722290056289084179069382894710228701799542594403704387526631028028840213706841786133848782764464325339101384253507491716847010259742829558470031433196495854179348980240743229392336709061899296043034314766528878450778827674043964717186778417256290000940535375805363473390067152514343504696166032995808346552341456594188531135093907273229101614446804897887103751344468525255919183950194282265266052141925701172048500128585600683531052992682957394964143803810868120640365745573644498501349275478441173836928424429156351012088097276896590433606903193091442040509608158884103010171922496425680119255666805285277868344141370507064338619399427562032978564761015203376826955739530813301413192250910486304568082713309879759729667617844819683233921342609065379718791187809779010094684983587791296445636965692568139449940657076162064871425760725165510369794982808392633523960858935747706580441158341366467812915216751053113082686558724810544612906634483297229918345825533981321257785361072767642556814940926764722743263064653402944366790039758773437765715388888101343519428507969511646375940381706021271281719765105313309523188174446901702499212183591689521029027776344480740302876653035517204150456914221917560103719980266079957502591914835890542119855454557923912513281197022992041893195000437310042273093000573802902200721528398952516992349685226587157579259558718305766222009720915609160253760511157053594417570836323650468711152353667182239913268395678772163832409149842436320849695889154608282178726990766397040627011333605737517947338188928379279494878707670933151261626798913472841838552500188000924353761783537107320007296823831760205120695011104211531895207304088655291420025183344902937769383912144304652118112064506890595172970265694507531594725819917127586740257325896361344963798499507920796656891596841833516810071331158963555786416698998024379249856770288882851372862313674059383769852125492590672598848685742816652425418197928301406832571627942265635348414389469074030434982156470134133632107443957374508864969944421170000984524664009034166852928264)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [29856974723800044570495402229897324,3179184781248341435964895009079,6302241317358855547935391433746605987690817285041530247480,30551086949545168181565,137590351728513128492435575540343806283,232511665344167056445784189523879794715949894423334920509606146301101568072142,20852832872608580061195873502108111,62835807817463957152382023369315153411414032194214487494946033411869606617332820182827080176614582657877940279807]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 26799206278755602647849871805236344729131293551704557885249672688270801209913446320332346226177320840506145768539565224627794063756507182403699766902523073573840580843721435527098251075443458674777517871259778413588967982886926871096307274267116108881998332526541455531601893448559316836091530121317375207148818231089549060847588112461551757661498588335226946788483295006193943314521353096060046395739840153728651953726231326847827034805199889032652954081663151748788851978949866674036673143401401113958708321602409279043981966861645893171114087801071466271566237198366439150583423653112354946681716158917314327921398293000184250880448419056791442132100960678724153777120175713939742324212216647402835662397394781845917794968172157196336848357492444321826665649169709410263462787823715527367068479645104462286531866133284058079556990290958349781618860122949864405580358852485939675002462418508374856325356198519134461715694071768823707057559380339542984097751614527009974153625124877800631849477844142210647720801008514218955375194768064059808759429578862566953644091067609980647565050380317984102654234018227992440467267516740988312321495062162824447640207669937834172400395737656370831478062915919368963578619337326525005358944668584632621686211193274564496557237895536631235520563886508188147026070452925649156733055348764112704234541765878162635103210300333241524491622811236789677508886214084559266386110100027974404818825978762574278802775899788967771596660844747081791202676374630187653442877826959816888754119529255552508655997151381673458923476928454392335821747333166926985818848439415344379587846455361771722398206177317167783492299652961563255460048333128858982776493403243044325441768100185991794811586717824002738043314326040703253581431759292285395278881466288619371846163078740459012413001908647679337019449262041010925937604819412002672592813088370680460830722085933781214439441332235799510200009952719047007438953957955884835185263839812407802679236814370988280992369514766832752473001604113224860426515615956249733437589061018743968251490575343725933218231954714185002917890360627037490259125131721956011820746143036082983095673964214149024855057194363154536209510535986599447699740432963301322485971045807047378817357975733236243732778524824234788458185427724419909896045109768988762931060070499718882650467570213501954489876584754280140296242571739125312922861276699768956707453817792257677475172552940438078518541903907303808482155211427506141646153331196846096383669186599736967687486579184926009562347389724378581446568001226935659770998787647761601432842365319984497299517826543210195485891335218969552846102018145474644591653516320833169473159068993914119348799091662753497195434554032335408396398700986568588824992314474228493773426777917481)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4080405121582948001594859330129,3733781910583041515824864041798,388074338762350189234428887,116241767384,769316567060407171377695869886061798253730794658765798,30506011840787714231125196656090087,295005647150034184015813608,23041728506159402222755220095015913,3080149569840360739476367481834,25962752021863695313052503131986923,388084079850297972158831596,3070273863969513885511768939501,305895129976429694563032047,232515972694485141165202236077720929399506479473545308970042955876469729827826,3464769506390216815163594428575247487784487078828697242797754098293749,34831632655246777523191,111949290488,2416744296976998214634350713849,374784861591768861665696763,3070233959382329738058779630588,273243506351186963774807037,3624823851101936661010415197182,297428516934256593459583999]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8825160652489164459831967451454005116013554215366911657453264813030604927459819472958586158676338383376092665837131816394989899428199435865720153839421641764463954133573342652185390460389441617373543806643127578292738124315564781200874659112394923979135641646394375517859041569409028718327512761411051525408818091102515527879249433635303909748723368360585487061299883600098808910773211499636855349421488345412126390874108574059459428887636502053188535920758321960733212401742137804353079683768588427734968929160378229307449351925633247617702617151120430047768727645441884313052756987240098727780316374592206059975534134405213263517306305446916233471825765372796291704849821264520319594543847588453409526344026953679593999372642801409541794372586443625236264599420482096377022825371848630743246382015988295223339509483504683750123314258055015785635381812882736404129020149228701971839127844513711560522791229216310190552519702702240100148535627654745179329873682209325878433565932235337018933242259216210282217047509905384303998320464371995657729392382974318719654190207067866236183986078703259525515856714964375385293019291636549227066104618505878852045272190145178107360807969839180333885433195641021849114188523371296931685138265812549871079407242868258316349411667200454452221528296713410692580995396522007336946572452973331229475488746479388721026112380888801672899423717733468466001161546739585202642904755929207985724229867917407788040353083519467800260541767730852792927645140911579537314502537824439389901280033342939567462717759790086735008115711564198923737907382206703016413703656619978491829841320042681771843186689704915532167060279780561200564662732299905974948515150283552048029168770572481318519025749902989355834732282807170020382417590041339212622295336611909701372802900068450671320576176887106817673825813689139978841842256445498139579516413164801820179017025521537801828624743150548350419459605222677599825932455668651547951677495768956816395617762230271110051102905872929498185637477716933102382705835209208062334462430476198602488567623966039566596155369255152696082602925871694406609931186316488438487168859866692247057619682612836037572237736445485486495273109722933202174836964466875140849601784084103584258449212481745222573736935946897599152316143132140899201945910616234489248307860621973332703663714316419600710092700422297826072157770210034979129896853226786280926939891278778432266120536531631271998364710863493328949457657639429730101928430071272925425093721959358329939658314657002742266963790202119812794621845638448639290908935890445518849901339332030380638048398363518358580160884929283830947451403294158745221126055185734524238905675316132664595477563706264879699461966972167487968698496262369374358360267677986261304642330378857327874180104379010757014487460783083488796)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [297428516934256594264890368,374784271350003903954099202,3793201823100090208032274455556,489630011036498777707060235,3466348180898822679940456750093,9612955464063916838501131592525276676139279777032563301394,3783299521305122770042350181395,361484464525216039005658134,70456386216624325530816945786311744535,32470161148251430591513,99063208986,25962752021863695096846731642182684,2047375332365407684828060050179816663686177,696982703249530651722115714368314422074404,454574999821002989960436775,29856974723800339718409370964761640,379620269776376397172644906,16771870052986848962692177302127018152024677419,92815523807296263030834375056246795618546283879486,304682956502826251099479107,17039707665120274029452260965649984994149538887,3783299521304906568672933289032,85080896283817780883480220993607146569,10385851610444499517067635195157578,85080896392761340043872143701429230677,3793203040733890052314860624982,32470107067659619966049,696978714916565614411619260651752140184877,9367678401894665258706147816666617844554133433610604092725,249915471968092795736335138900214586680,85080896283817780883372101615322373436,422942683213993312122920835818095713755684825342081964236130393409,23909826915584906829123,302267467254038449236811077,4576057476125531463,295011108088938300936133960,127895220419994674564521869248765150071068923043153,2545476756236518946122540260691,30507002266568192810809319411686741,33649779844097590304087,35420667275173707652441,26861378024972473802075,85080409377202842203191129046980009319,23909718829193849740649,11329998253826734607902158768625091631628918124,11285538356791257764309948971861605870817877361,37487062721259958672755,383168100815253521239532163320635263188547134939372916,33059484033738884521334,257528946796050265823354235,3654553752791684163433583877502,37192743608169986170239,23909772878986988363136,32321614270791040507266,3783299521305050712447506161027,2080011867345974157467495860464575606627717,696970071039894946381681397786508253994374,3724005336778040008708384890247,25962752079892577412450068075027848,3109852876342722328979213032842,37191554706249825000844,3793203037191682791817545260431,37486702611429177892241,470287197922664710911761811,162183666145628865762756640558666685845,92815345586478192942075528504720731253169817165209,212686865117708156677037263273415974298,1383012558564153099888230838003580466568620,295012731564574974148910510,1904778086643948383952859390509719471837529190621762529723500430968465144622783998,30506011840789780320504635842141695]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3165007793624666790315927949333305686701745313878800659390968596177475769462036852837627786708434816731196237532548249708183629809782492599277330472450430876992338350268074035568677252174919497423030054078571806915127944913339562870473143162767296264896430520879224640871241405065843619893389082687636637736147695594745784359530662112235944557323976479176324189690038370525766022604272938027358283317951868042514735174425010738892159572490339261341768786300327265992334162304484736546938250079571839687306069979405673693557257079770795346962482526232690706775065340878277807306282083896463985162229808378989062380256820581292440629721906479348579433732156476929450978047966610994320129662874096340295448901598896325795286000064293785668884415824782979446172467990783933027411774020833681504884383969669862080688887007171273390663191071818106343612426159697040350364346886152817808160927029143145579613261906624331683808569118733958670512424352295266757629267183717404685592478125631598702577861800497530176107090783501237910738067480340472167064408441576508166309047434161764618852923256498406807683326647023878397683199566152235844251760941786823234620969447105544869235240425674773689963416524557951936317648154309874681225777957800312218794324734267246412704482269203752180935897058270459976156431196898406406593177491287423065389699619221523619535568568966322336114088881364695427098726130663535434349190569644199542693124279220505464090957421367171069213287433697218759459495996737604681273812681617771800833430947978310896106861474636511858074821417665546609269995146133717496690602571891762096268555754033118832512970955297658427585049499591279193477961288412548449449511339005934768279544646580058361076624257078708737134379373593397273030973230036426234439791620492999743746917641579773316464535660900647105036443966461654924991348176711675286262987510297307337036345713521922792086869146969956760322742870095592710297441475997619801230648015410714445261481832620939163167439209067624909814417195147998650139633338219583326096058135868952589231690115409293919593948451289714405974544794264327995675089792816722414958945158940464426991251109187505384747728346370900517736241169676757470273225939477481097844783399121417032062263693972915174232714263863246877661345258687680071311898017518982832735875627141653963052212339411916981616760319148167501238832282029237202205614765536307704225537737436913303297617619780197089899321874035929894344701103008198806879126189030566457354611543458737880877363771388360447290443312529155604118046671093077660273094770527843674368454710090586470037359330780546893609479668981147609850186344469153494496255280594418177803371248031992682232516163504802768126238478354351025015727322810628585014111329054427626923998543219190200064619249196271712013127960093749076487184782736603104619839862976673548383341878847141675627956706709319692165366203202452989192055493276650543235284676335256734017131341613963102452607796087956143243670977716632246063893037643618958717172718919942500561543385164417036040941042865458842870572385120)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10385851581424081578169382155886084,25962752089563983969364899496500741,22717170333583424789525594193960472,85080896402675740690495679971961871981,30506011840789780536690616122515054,33060384698677232180862,30507259758095331026126583596064383,3464771152898399243308707894610292964818925985124876496092631418183496,85080896402675740690495677771059339081,374785156793719442012577611,3464762923568420365635399036882195977417763831661459081393737416220492,468280382616925646485327670351186534473550,3464771149886150623896361800814135404794219433945216489172964756856656,3464771149886150635868983213828892110718805583557006986194364148916049,3464771153100419091149795796094590208266510244772703888214889384025938,3464748109808873373477566688839809940313613132389727085287571280797523,422944693235198592638993878251877359020821786257136795570733490004,422945898438731786881700534723446614892773677909382132665359966037,422940875948185831959900148878700818424277547074332304924807700310,3464748112822004818081987588899441147783159374684241185444653769334615,3464749760134857867581100971529870583423221185860849118481694396948312,3464762924171316437229438211283331042227261047747774187120601185820505,3464771149886150635877021918854575851374075222799264383269803412856666,3464721781735956234180892209332889022705533408615876948009757703053147,3464731656370458861085123477825104053494042310793680579175475684745052,391706724409732243803742045,1687964714027935174759746394394301533069153,3464762923568420428495315254040601278488965675035745642285244772949859,3644650234838908650420291542885,32174472690159777062759,30108185147923100737384,32173968282603196325737,32174472685761461821290,27451601799733551112043,34535655966782998519660,33945288098829449797485,34535439789602838224750,27451890065298370404207,34535655962384952008560,31584104809011551477617,29517817253581004349298,30107896891158669959027,33945288085635041664884,31436639013189729230709,406215605132538870822870902,360275537912893099765473143,442485446296811935570009976,442483380261475680100228985,336094069753274360757034874,442485446314837330271346555,355439244482743809409621884,423142632894712303955419005,423138205676134613663031166,28383337897848488031760513763148438290760037789708723174684544392437342080,308303831273901293110206337,253902021312832249476521858,28383230033379251118479975375982603415474188405352545012310028487786143630,3070244848864345375677988151183,1257819624170995367112986009488,3723878398533872686328894496657,3723878398533908730530352504722,67796956609947007405797159546214555539,493256788495342665231179668,493257378863210619048632213,115168223126,4248692427096181505826641584024,4248752881947676631531862564762,105504939931,105507102620,475112864947218479671549854,475123491568991181428039584,106578026401,106578550690,106579533731,107654651812,484794307758040261008236454,484794898125908214825689000,108727869353,109799251882,109798989739,109799907244,422941679515299648691867821551388827051754914458241133109475975085,422941679515299648691867821551388178014647597604787566797434822574,422941679515299648691867821551387042199709793111243825751362805679,422941679515299648691867821556041206166640534620086153609462325168,422941679515299648691867821551387691236817109964697392063403958193,422941679515299648691867821551387853496093939178060783641414246322,422941679515299648691867821561358118149780198111701381850583703475,422941679515299648691867821551387204458986622324607217329373093812,422941679515299648691867821551386636511900005845138325355631648693,422941679515299648691867821551386636511900003778994891713988698038,3464738238589334722083781194159866971563444182530675801774174113800119,3464738240598350592330191035555903539881398403488845937477601108860857,3464738238589530917434530065798048523140338720652103613051945616318394,3464771151894700549645276841596026256147389820768315932344631822294971,3464738238589334722083781194148969960453999442204610391493995580104636,3464738239794881570200695897784922493710817102227154144775845985558461,3464748114830898052760686672027470453240300251797462871724951943946174,422945295518259998441551822712116838555463872634388963718947839935,3464738238589334722083781194236090221753734398346471713845490215722944,3464738238589334722083781194148975277365982581868102006722236701745089,30255578934535570726850,34682797512225863114691,4863988760683454406,4863953572553269193,4863988756925358028,51627593042942017615138729138764103909171826712579036576391119,51627593042942016901503985774674718639702776577551290120183762,32470161148247404027860,28383351367950602608002146994448203438017651438401846147900954442967457752,423138205676125801732087769,28383337897849894494930958757524200094491938585507758273956749265775534044,1267804147680352996499180036062,10385792168770284589557585189576673,2505892906980683546669371760610,2505885652097600298778958634979,4169536812676645655879899422692,2416677798529620899475105161190,295012731564541987458785255,287752387290192793398779880,19797969280834683930549271726268393,424348016777308802272927722,37487062721259959590892,75533788068185998181571168637184498417774350042843944499027951,379627944612707376683655152,3464669120166142020021410816559824492633429104316838968987105130094580,2198793095403964970727503339509,28383135640648392047114424168096996420950203708582727578910407365976039416,98525487097,422940875948185831959900148886013357253139705722300551114462765050,295012731618624756815863803,3723878398533530386369204690940,3070237586602510439716138196989,249922448552422044946299815446302203902,220046932590541312071835647]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 138213974146615694155191405878212243616910313915408977546281608617786501644400246890863993460214254542049260358675048998097014695447027881622710767904000413335537519681250618282324780579566430876078609440929650657534066104010162647653430715764635359507604329600732484366044375092063215643862771467885772426587675202980434633482120189868865900143840093317786119148967912722710124695093306714218534759533055750779960059375707467956276192067765334648279303424098818891080803184095776088440415270702883654466726111898570057829794899596888373018326756509980362250311652640024326816262669120615126109527058237799058407530063476679835423759343932328989666564891915636188670774481393197341435324929466800947547566726711275980449820965375721423862942338141211146475570270281371463422170038961055981653325329853728207990968865667922361656584508729782504564724022182558316338723661631087649321194036432947994790319264105570213951717435362027242297250323189844363252495992062506408268461471534652922970021493689990600659892215046539243406116941498868508996776555945246860075109552284310571823219041238520927496190112711765838252403264803264504881577937418717686119229020106892112192161447245648778789525896703992982233120511110042496350100328231101449403586572244549114816120848066663488975086623535418323025914033945850185690845360838201641968772947203151199124253226100364229986534520910594307923053509723031766306757506071011334058817131772773777819224970697903488754247169954406938179391638063827842194441804871017846699188981391840479829584735378916788568050819076708314778151252203610797337628993257390917747631477118772953326039081504755078146204151058922997258956305262040832002390675302710718161229908024807651955650537396352413723025127410220437384185471841234337117091719241426048650109264586480951454181813509746018147419831128613123766184556699454713401857170642487526754789456033993342951662565483417103692776452182349483395131311170678427320991442685133381555474406093677834664545179419317502420869722199748676130752571834052163630931540141920422206087453876239035032379578369726014054831776577839210816043678289400143507165153322740393743642584701305471683807066385323067538006929587548559715763525656677170825467022459815472266149236453622268055885160741753718855440959122249867633622645918120019416079556659609039471578932896047723177993102357145024519558580523126823890386959845875640621820788943648444648149826126816592469122596065323204212899191445548666323267373600755861254265176832200346287381762693223606785241560864385251839783624419425676052596591499599630162734222997780608386184993568046654493526335285050798375035136546146759594207319633427226342356708278183980498747199137632913523500771351369904355862642383473246323246169511128910480523975489465397655298660497472493225499273287932088310044591067475410385569130485525435074284113557056650905349901742123443805828637832292306034465192983216740198659813962381369331993936366409785828877259550397061508025973558429247956754117262061370337479574504829949904492820753990196441285615962752438858048189550833276924970885570218528474896819256301192832987446545687805380972402124182417304851372977189203463434520235981562542032772616452578372072116371940698779197090844405086940079025731143960844606445782665641960210259019316207606773744175325017652822205716161250146335257369387556266307270766610)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [26861197825993812516864,3070237586602564485112032075777,30587141450182345047163192283668482,3464702032265985540346733087368486223990442178957280665640449231200261,388084079742198385351598086,30587141450182345155275974572285959,302264663006639271734517770,3733774656585365948081374044171,2060145022143449308805405614092,2476148492572930182314990346253,2416735833167861145145346498574,2525695107773648276458404782095,3464749760938326901683217522315612989601225929060643273026559301034007,37488252071820866035737,3464738235776898890520925195037627144992738952064920883454972194103322,220051213280179667255107611,4090300178973663786233016557596,1904759988718402281319291319143485721785825270727271601710767080928161805407625245,270825064199759061132025887,232515751838598752455870460119860511351086171693318043979571444220677883600931,2525699944067294602927847088165,3464749760938326901683217522315608336573073936123627974439747273531431,3070293205454462146271476523048,232514647303034148523554337860748566444314349871780395222019590530764683255850,34683139858365310705708,302267467019820483630145582,32174472685761461919791,26861594155954623848497,696973397598874853089400212353379520749622,696978715322273227600782983254887592304696,37044413121220783448121,27156778182317086842939,287752387290192760381087804,2545499734240176183113789087806,30587141479196564826024868494221375,2060145022143431263619228377152,94230650945,25962752089563983969364895201009732,85080409258360599022162506002838888520,232514647060351840981358830546973412162675697929632372114005355416292734967881,3464669120166142014035100110052446139671136029510943720472007387553866,422945898536823474118530436415086668086904662844796762095497420876,2476109802223759500195002425421,308312391481982578569748559,32764300128355721912401,3723878398533314149815147077714,3070273862641348312204681224275,422945496802291457283488775100328863807599528514132095260393644118,264782796933714012697239640,308303831273901288814616665,2238410805652363463629657448538,295012731564508993519984731,411048357058066173695500381,2198811229143595156785464647775,290175256011325970941255777,1399409259918295420372155219907279434948707,15603734551078602512674677235038285973085044911590672384760492336504509910726449471589,2228558066273847025726294827110,34388838702500582400103,2047364697973484414159784232609026472026217,25151386309447765522154606459920490,25232525848965277569521101042524269,25151356591633120091309052928172142,229723652998950395410489455,3723878398533656513547049148528,2387020430027524740010880540785,3525891407391679324835229606002,2416730997464582686614689030259,74445774164082361413704030236035981429,27585225980556892053241344731947126,305890702469599640033042551,3109852882245806566348700852344,1904777180140908804643559718790664463837169890755890043421976651229473307546787963,307100218566825491315859581,3109858921414632362678089490558,3169340504202357646005953634432,357857391305911442713321603,10223433859156517706547049635324037,287759176754973586400649352,31878856388623303712907,4107742508908421260,295011108088942715088806030,37045314008291889782928,295012731672674566862413969,249915310094987976195365314162679619730,2337507670653596706381431480468,295010370201160965587345557,1904769037846783552429079752419841198485956809549718775495935584151327565369221270,20365995605281247586097345128964252,232512880213287062597029220308882192903470530676864849548007645685735899439261,28382569440628759253516461667369291167883374548444103872734955664648872096,2387033729982698209565729759393,36455018197933184131235,34831632655242214121637,25962752096817538851017280992878760,3179184781248089192591434490025,3464711907703981751224250715617828482607517500221348105928432386220202,297428959638095568348848301,28383418777689895946787482842352346306219696168898348730418762926001135790,3119763651097492908273138933935,2812770241374834219821772185777,696978715322273238481558189741706977779891,193451598171349688572158132,28042438110221288939702,27156489905753658499257,25962752021863400093072132722434234,272040040677724198036316347,290167581445112009000788156,168822178809387606603971444087015481534,28382866021435665852862009742546751085378049843192222092222524284463915199,3733781917667420008022474760385,1904761801062291294079037315520376192738904132647429150510525796845853687929544898,337305357765055501694083267,67797605706495997293460516603259199684,37192905966481298563270,1904769037846877917181740593200193892485867359590725055004035928294870905512698055,5709682303027043341339262131244037075901128904,461828554846816746537984202,3783299521304960611864435204299,19311171596153290128352630305923278,297428516916237797708996815,2297896001934774965064701190352,2287990063768852693607158784209,62276107467147748232643990811998510291053158996045869745512664,301058541308287839143502042,28883300220580402643788181124980955,34536448719079704207580,3464771149886150644856487978615643380817514835008107256035852956901597,25962752021863400093087530717978846,305895130084535885419651296,454574999820996384031809762,4143813095423582435,25962752060549764298589608973476068,23041728512206245164304391738007781,168167626293139806569753700024512585958,168167626213903181131345639724951937256,37634727000958949564650,696978715322273238487904500235598197956846,2416735832577565334785567105267,232516304059174813956182128747711649649658804553906492044330701440176536592632,555407955725550533873889756378362844356858,25962752079892577412441267955048699,422933242207781002457120646020288926572008262195378388479826108668,3464731657977494985058729170254001080044942533103635172262088270586109,3464762925778352561203043903712228068778161270057728780207213771661567,261155133526676654541414657,28383337874809013307248807037183692716021934008049960040265076117255135490,304676020545159103629893892,74445774203715787254945616538280206597,25475914804104092455817591959494920,3783433726238289540885537300746,23909772878988867477771,696982703330798934589699265315005591986444,28383391796348656149820165558888438327575776109078783376706213716907958542,374785156793719442013102352,3070240004454149668973682401553,67798741600669224645452894423341998355,422945093915328778201128153014817760612623336248616778360960229653,1383073708244919693518825412260563230990616,3723878399419406515649801625881,24339485793635942417321298967961882,295009779797257610433044764,85080895838114635599865756829499793694,33059303711606328697120,25962752096817538851015077942567202,15603808674302179731832515314529554067024475805888838178571092729439370815363353583910,577178715886279451109385750502753301635368,19797493857452180447155474391048492,631635859755516942799583184777927449518383,2387036148129485328603557601584,21253081259657554469169,229723357652873638582657335,32617194543530491060536,28558900518836120726619945607930169,26860891458073311813952,422941879744971182628050662889731717443435533308780903409071858046,3070233959825051595825124319650,28382946932540253893884307448499341705115553235676376613155197970652504570,50825227486444883882306716950278834762344318025438283318075903]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 512318260918400961834353808829448670131142336570660889001008151530357248598277332738809324890883534611818951856748399187516937632939207847605639955743884462561950872098330883514935278822738539663949860613358100310665278244105076656428410136117128981483939583118218126367020209754960123363940598435955326167351443423669475557310640572574895744832104332736399439601096946362556433029761556630055291423983782658459657344465817294781903950202307549121063188302321150844593500098634453907297053473951562703994834284981115465016751952153875070500735360173926247815113765061024649850220630901669992897247407189092428725960707470322869846126044246617606533383390984896887425933200219096924247567073117323091751347126819219071599998055354485231201902328500242682990981003677114265717014077829550867349149936155908774380043060564265056109765034598310125188398045335377156825333663589481847115163310800361913139898408042843162735905774974449342805538404288323490298738895522161217447560204937443721097190415105325930811654501810296414776746068148827025851102931464847201878128814244871062366665465567510161069488017729301470141414646359175987784231309730501005719851708822849561502908215327130517900893409638012376900749535247176691062057487782794461173555386069343483324579729033673867544640294149788459473442521631430883317516238393404791687376776931099544734609664432172437137022278194087995901490677629367826247153552795682599162676904599362466253336669158948274801812067091907826404933135855435410524937384648310516011461692948044983571359026206901527024429667827911507850839809322645962090092442020722120115314990167692286870212523244585713104995592591362102535959867953129736530694597818319474723023317649712363487890267485813562722401663124969557299930827764203728028714902878657354923495664491720334282405681902150662887374757630672978114084760473823190134533034604228700617237088480129893218131106953455986786435294055391110417690333833427092827343863177922915620080837517806236877824552655115456971915595631667196981888366562419792806137024368586042239977124741968668017399218412306062670122947338874063560838666262977904240553825546353905485200982243846308440776652809748405257945744285280041567913080296007862942205563947294224259839016109171605533911730625170278665857069132942941623961980319296096542022710572488662888243393603945286936082748479284349366633221324488922795749511206474571291507191658570863366426605824140060750781092579690226689333907335095466232780330184369333357611937853945774438834579284862340958021671948606377996235358985006163782104421015844665475902077824112501476692435775660084084369200155212199367324317159329833723712013156714187403871209753118205519011053599567595064009427608525017753195932513991989159961152754234382825564366029410734282430110427090819267875174578303345420959458763445552007763372676669600694732210670803629133988445474918916009832922542686930215646072800913939599201117135547023973270695378946510463450819468817939347101823063160443882772835094166948151648147020967829793241530779821610672870840261581269555649886515514950813878541320728697534755502196616576201745707701344046080803915824765533971434855241719471318622457484060776973400879621223557271142101342931845952759919734595917764285378133912868920211287404421484085884808147996839350626748472123530623599017454443142170644782776158513548908119198118222898311466696236158197119102166379769334125661574138829640353393096599821118321532198282964411210966801036181942152250953856641593897360846796315046881822339735665515816)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [305895129976429699126927896,23123214745057472890819718314336953,51627593042942017481323368246575860029351899183781208776418074,3464669120166141984101354280458068952973672801451554979159600878494492,2060145022143431281212756730653,305885979526585640750293790,295005647150023188899537696,2416735833167915194939288625954,305895130138592277502960419,2476167837747515529981718930212,1904773562742534365252618397916191576494335715204059496564009718450131819677262630,24015403015424706445376282373137191,270830670784978366701151016,19554233678300153756698561294377769,297428369414349415783277355,3070244839271966386558696989484,23041778062448813709110373809431341,25962128096456822802563099775247152,232514647249097800143679822265384562132149397400081943294856464124326672507698,579285906007988436431581652728403278976458865303760303301979677500,2476149696628070683185024574270,9087618902005669670419954672149312,302264220284781517201023809,28383391801286776882427685944900072729258121248870063662011937190579184451,127827189972884206174803080740814592510772185239265612169260449923758123222745622128796486,1904774466263830766913794711248195045058273992035925913613222646217631361294836552,2228552017806835285576793924426,25962128096456822802563102191657803,28383405307589790582728179828542443930056187288640031564028671670820447053,25962752079892577412450068075029326,30108185147925248516943,272040631477986096472171347,302266286590355729001456468,212694653870081251430629978591428780885,28383337874811424229320502778489477203768431754918292325821345256465933142,3464762924170948572446558827616011287549945470540662778640818125054808,20852822964247396924877779189244763,302267762492004611255804764,615300976753017211059428764651775691268958,3783451845220452324605416940386,305893063778893483495564132,310731423838972927658337126,127826643323026411370705300538217246975874486654813793973632960336072749412970047153808232,85080490189924980418096507144166089577,3070232750013770233668269220715,1904756372534600387709813691568498766346670704234773545258287270131193822002979693,295005647204103770776642414,295010370201167567222088559,28382919928162954998439821452767949210470892950425121529767812640176776049,74445774203715786664649797383481402227,960849642111876933478133627627552865785847847724458896,2505882017350193135371082408850,36749301299813494137748,257528356446190115056558997,2238410805652417500228116128662,272040779520321841877623704,67797524626382444011397843746247811996,3367337155682124784364033811358,310731423983107889223967672,25962752021863400147132925269550009,3070196483124643542324197761980,24015373314535170207209913720808382,310731423983090297037923263,422945696688704942153274539966776003155599790593068711143973757904,291385954213784485354709970,25962128094038823589387852846212051,28383405238469558996191166988746772286486770581287860773143326558908097509,3723878398533818623342425711590,89162127075863597882697831419695154380703912829930,38633489357375480258183873767033673397074288578142480911991687019542589194734992745164751817587192085927217243129,6302382017945949660660460398443676456325475540086379521023]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 344477658665940993431368535926088061801527689332531263390729894433965478448416043455569496659863131582887428881493627094311876196666852435084584330572553309164785911565581902060751923153098436504185770308231826730736237053205616515648613927012511000548096153250896527758073658390120553060350123047727459248430946113347694513514211291588874367558794894265533218715536800357385447945522033907441296015820657826458619139817852733956904557330446385569477011338588772763417235641519742243702669244361226019195642802885792853793932515134154632810866289206037806122037935570936026015632907575848664888154809767448757551451279269848877142049246091194179167945001424764574324913750224679765609865708975550948699425522084441264544268453121201052700548930138829549076957972323532269481117039009392298335402418502193723081950077772351226629563492217665391196365710915533053134201402229523232202137187261877662182919410093266278943242786419008693226008822879364159168826648857494079951680494671505140911301514268416571773017153810825176316072225033425966231534136068730667850283649974066460591778370838713410042939182321955771380602713218683270374445342247468208431351724433936217840245562067183549900511217922409935618185924991503077224645947191795401775202563942949341158206845441737084449458086457354776375405357122303466100120237410881552473363099627578122057485963156963636877196168930832701097455893753175152133056822209527433216320129336839354523657511896571602308308279340336599481616104631610418424155664578106686752343089927330969996403638267068731419034794603876951120640407531578138076579408293110047439783034041877899514513855221826967675853800773751840840517451613296713500897670720720963811630651615519201634122240806005611103723482964195045867710860322027485436495426772711053805039717325440188264101204766942586008867418674894854461188253978981448922167011298440498688941690138056310481290499003738410858231907051004988705199004601381711543741649588315789530504974400072256703579194692781180240007319485786395504390735041155705267215320253100987315294838676396423174554295981315350721934847222290193835340344073499497171820850219129297419951540070042769976457166584596871725722125725413894436058602003107171974445374379609267924835661898033693570370555918125869028767589304254794066591985411948298513730269888714390307368893380478215803680306497449159933227657719370217982840594325827569444136082642307379616783786999140005047982014530282266989224323514085118612893312568988623553330372630779434715077462901179903993442811353212058372262770453820387461753550502851820001338484110642791467499386967697759853853255220139886315668750113707520662370742135031193887983729193578741367060233652488804695176327542128462817794487727087789075877279589737281812664074284631526369288085395803100358621127540116266921910638199930137016563123272054471393465252604754466843434905657193202435318652455643090734432115886346455031504303649449062789032912954700914324552194009612614491381049288584798555910559776920454253032150516723980560960156702690490523538043348586024)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2515783121436420671368144135242,3179170269858320935183270421652,5709606068474520408701089974772320432886523029,3179184781248305345582339826839,30507259758094297918360070739731612,478752777568851908727481503,307102578200817654910198944,34388009943404070904993,3723878398533602450560311927970,206050948077412309664923419522236621992,422945696688734874072539249113782197527020861014800923165910279364,25962752079897299832967334202352837,10304058361208794047365393947501772,2268149173217337386396398396625,308312391481989175639516370,22717170333585490806856248589952211,196735561181581219042491285537764320471,3723878398533818623346989606104,3723878398533818590357076354265,253907698650631610280138872415893890275,11240882405261345318015511984744159066368943338,33797822254624552363244,276871759909884328860099821,2931567749578026543114636862703,25962752021863400093087526690989296,25962752021863400093087526422357233,37191897052389272593651,10323243193606833109676427832760061685030465207014581937397,3882326258719940343936451814647,19148456740462739556785849406530810,32616690140372225664252,37192960029470452229374,35422018535405181609216,30698553024673011180803,26861720371111921394949,3927605124642088198,51652612997558112593159,37340443892473248228616,422941478795178658402925910012223673631396786494662171887955518730,3464769506993014756155723381945799023237630981360189784701033778160907,31436639006588096062734,37340461887071689811215,3464749760536592312794603891787548224726345409407796363009556810212626,35569556421802632586515,3464669120166141984101353879017432790068781176731556102894552313931028,47815762257045511873813,305892030058630823977297174,28383297448057268208642843045001142461163638434923381569349074295435732247,442483380261466868974724376,308308554216915279507203353,276876482798848542256014618,454574999820961199659197723,302264220284781502705280284,295004614078322860752020765,272040041236183747312166174,308311652477198167364379937,291384329711228145885455652,305891440501511969968039205,2951402603913293970901254087974,3109852876490368361153159931175,3525793483957514632296224040232,28383270407470833233910004571111120282977880979085969397290804988414436649,1109328479248702872074074793258,4248756508725117450018513265963,232516303910895109898667400160207080348260804619090016908185705724873754453292,1267792054142494204109090366767,8600633083084024112648552952440112,20528274684314353165447461222393137,20608176124192823071773857920722226,9087618921352024811390322480588083,85080409535686973853808587003133207860,85080409535713575534448336886492702005,249923746626636680276808676727407650102,170826325554774173964777024070156428599,85080409565416877166995646704291882296,206050379892671439265848464571390043449,57163132643667681455728475384666268986,70456386216586847059251190246918006075,15603905025985958096615419437464902990454142445056221254909744707539870865290452444476,169496854308714830139764693340192056637,555392668548685893131951695983097139045694,15612209517943605191394862202922440310777488703,15612209523925131172426983630989572082039039296,1053637458062697760418277394244034501544837821656933700,60664682252001687756168255950697324383790985523155014730851662,305890702577699229794444623,696982703249649478249851419846930206827857,268409573888093161784190290,37339633152170874709333,769311085983246796776131302159158342012528394280805722,211586961295173613380838747,3723878398533908723924691363168,232514095230718042816603268332136755097727349629613699161695825555140465567075,3464769506993014756155723381945799025428170836270869030964419497993573,15603867963470371932002916377358772012703606519863491691026436569347657825593452307814,422945495355594712791829078764113814516809023447926139343118181735,1034579369467819038841053241083052052129128,10036533274850162793946277426873511565196928365,2228535090779325331316591240559,2337514925536680037839022499186,2228535088418015971499210843508,15603905024176264896095456458845467906078561085038687949477302456018071324248907883895,232516303856968627715865476994862528770251552556196739659305066864599161021817,249913362567718171992340805548128904570,28382569440628759253555377071600311049552332494091086729818917390741579132,10385851610443466499399507460269442,127824700528132488687736632951824512882097520463786481423934201448943044320427767390709124,5709649635920062369640924690346049164469904773,696982703249273116671729099142382898849161,499303630770310708948837773,2060180080992452322434877007283,2228539926335264039821157901748,7626266579198922696298173474118383613796237653827523093952,5709682305685905030615137425024102322459289026,422939871023375999389710096303811882994375520800164667707634755039,281713808976379604833347041,1904773561196286998248771746647737217423433651700003394056775376820210526059406818,15416364608281867225941056737027555,1047131989433299039353400177051216571956315979685661236848542272317139390822229127452427199974,232514647249071468454906881102633688648809061304503169534436954019447264159208,1047131989433291628659688988814709463413275422563432405020516651388539861968797399889453426160,279289906552890390252824049,127823729178868607014122191017420588795565847480887744088136832289345819140767734664439282,2228560484568226127152182830579,38633379182078195737110162034312377482009076520214202403879716082054490068127797363342972324216479110162786723327]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 28097599090561435304051663575779233982071181383309115941634291843852815496928115538652940966945364878101272725504626239916004859943771690652032461354262742002173903297648326045863349497978327783199748974234378523912345058635110828228503808206397259304584079563182445581644735442490010888565135876354450637213764122676624477541878432797221937617512283421043836717715939710346445680539454329103314010357925358104545113195270859028792641868635571274271875710892902083339703899829965676271493058273124145015524240957683422543240411083542569155721657475082944652062796604500857216929927135527535648247226193545195503425390571172725218305790919353265429423695181478425281263141074595825667969930132212619540223322317326155305579576927155316635309578981160323434520875416253194378286305980282852584976930097413620800725350487518192936854235737668682010331697862262475985363158078565420912588990521746963512866341845321547961879391261076646314981707951212998498934910240706218500338912784916001644065194060056595414946168526185520050544940679706169475124837132993268467125864105910519921590153928963115674612797108245469002803534860496631243231232043065478700866244484447458593369701587084352624447792762717268235565923175671007554236628986907947141813159234615011050372849426006256535679634645541211063293685226882676402965739237392816445510047774404199813998494899348980460504129416749534489323426846235572309968923325911641591050150030423817314160408676487501539444656865150054736260337861448190406152436324041704780477529469474508646301764322036351174398729091214481173983211250563714925252112904776258153641102035781791074839747077665144159711981448557111593941193049332993515551190126704035722958254958509758782457675763204544051336621667085694262051546278314221625264615042358544381835252111053014004286487632777986449307682840928367855574654887482428133089919325397711552113434329860504837808938399736430477643921586747266339349733078765440346828751810832634502222477331222512520717453393307493562806091294178040243216344613280161627227243886249616846706038181900108966016003972426953986948139880603239148208367786996601928533105352752021434197876100522897773428230896801663821007307854622562851900916756578589382668228661566009101376451101031120447020597764944594153226696714220330831227432919718572122351119375373884893023964916794914556178281943973636349792625956993300423051234506155322442329421036648011869597430677043647731264264228712461929755460152661601529998639433289746612664469474768895705234693769822293682479709236299215189179412912555090753832838890161500861919121013499172704307054072059561010167270002136424720555810073645961423835463028589400603603892487530139604167460696437655175090399472137289907115645322259222045112007503176189409541138072860243824588996975936988632517841005969752941984008442995408628954221677532909424441091656193006689954945492991217376255948383007599528294970372001368286861733185786959673080912353037721026879947811429762412290786674133717996564277803641373560794448758839562959828242555625989779666867883000802143482174566746720932644179283801510445941021914439599924502006950032066394078381783389459274057922809014761622507742417097409239704945557761600767205050577763418420877190692970453527801525804385547568772304931088922210821725656849884415249190564166071127029849988)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1904751847528839561883134473468125511478529695179316683219394896134295258011706923,92816059319224206472293939319070270524451829622319,718423790777537289436037446810386512863284768003106358,1743228743095197694121862145592,127825732659918855391481909245249871164428639667673590885376087176764655672543514431759938,1842262738935684133750389155396,1383028509137803569938910348860393979061833,3109858921414614328486222702154,10705294237449361923363236124194195031758546508,5709682305021128773410790983682087605832558157,304674691496660344432862798,8118407794419809638903987408130606653158270544,3424327942089180667499538046172674815916187279449568596985060252132948,6228780301869749857657093741282652601042319608744315135573,10304078168249422613473980783994456,308313128414886849001104985,232512438447600976273608165960077218930737998526832033706249653904465271367259,8578341570024267950090680216642033310870085656742401699345636667846784340105206688184034592204397,149553565999368174913347941166700078709,2080014525801965732132583763304575209907841,126291832634695676591349006155629110919,3109858921414632362678088967823,3424308193021680169419384571529180219367644074651183278927824288655019,127825732630276080546728963217016566248753058343185349771716344383587081087986770918680426,5517552713140448786979220259063467903375832650964404578172,168166490389061856323753023863194560384,70273440401805124461734274753405702751741900316795762827672554979669797234501787388092470139372349392,70273941044148965403188598913450151168238643503524118880618927829756807264993839386160374555773675486,307094018911444295491037151,1904751845761965532221569321278420600400725591969708284028910136632193357282453488,70273440401807113754679910281361026788278015356599166502750648677893513260943045375257415756595243007]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 28309683599773361612503034495269233761480006971247858245066705962947991371933517894886293896094664122807731872331856771880974450874953137494904717020557421890678481093435916231023282467707891150373947681431707212243675069671592356701509744370577771889547958047465057129799709766484135993513243571761960841124309980345074294108625472647172057626965373614466486216515112872173108848091070413262129678542791284060104442660673811588911224395230426735847362046285971091100726305244951922319673353135941263723080633453479883097649440950044514462423530987035839063344060325882483505506816024992544762689857409211786682236992921912276742294051339498995885510857540007837994085959464587182567663173792404759896265410245539696714177158327169171663039585206018706570129232990111712552445219350535199658215572213055733535235947546481267766866354635453753718908653215080864553869231499036388445604408438632097188709921636701167268783406711569485424635416309520911158155632100687712172727889852934733523926018315198428618456669940676296443912777426305870243784979698669384166454990120567242284889033502463791116711203762295414275942540239648124393013869590279580517784738058499343757912981607628122600653812402896464278693076619655481992238679139565406422766829739477631286055901966315978258210020415207841822877298255521213299451414064959127722243191326197356835717501829410245294914563815781549270109273945759295310838185216022465715979511665985591757466343512204909951891058407077336368139333216374827110740639760896417440658120799321982076636035495236544814627031172230340043896810764465894185680286286294999595259240384186368383504394979132401365251760479361288732894438805775815499561963154979628173241143247119906839366162979544673668968062728413591646192068823899115074503835652192841370119718238772219757839655394007687397486488713737115082931998494933856553934316421298590140524860740899223251086554954298377798553878711453061969232460234759760101972140771004259993432926351263697177394645147768617147614456180647607078813684953037731198303609930525800053372742708608926253151338868318435320801863325498013425238057639272012644743782887438681605606525950408553994462652346519557002729279962686053178507531077366268202417164750215774937478987862010534382418331686100042334175953864534224724298557904359958544503206912568574420334800481263107260113495813847010375557689733087145378046244189692004860211090882661835408262783344012113059355320294056271488261597610447212716686968072727950342755743340565032973237136886243873843567266051948586258454562913692571876133791879589486873537969161188274533801631438195043282865780527278103370436686990251513544421756733244855504979943781750939837679956460824551860476490109825979575084811980905767387160978939371445114177995077705761295982201582774934420435821990843337090199327294014134056316539112134339191430128274564097317619327434759488)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28383337807337501061466639679148620576021524397454085972547679952162433066,461847149182795861154801710,939943596980977625621552306683837097925050234303719473,2416730997464690779602815690819,28383014287977896988300167325875015941386434174708503430268613279552907605,1128483882054815427291976250097356114758292156196825450,15603727127719248005772942014142620602216393466697392697009549770778516745698392582517,1904773559208139198088643172694312758369785956518365950516999598136953772861991286,1236237474771948237645946701200454775748410263541098884,193451598099274489729493382,3464730012874598639080369646365553851938721843293474033222017650436488,137753666422673856860522377429902136530600011213203,19797899940475415222563374520641940,1225160094415779826884457197068861739444630,2139382856949714265776266062234,1047160338982783417228880036434907577690748581265303767772183700076350834713899395710138100223]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1063480892716063951030435433559296564043215336966751983029385116770855271393828091855338913508004160829548702974547369639667572139678008299906139442367320081181438195796199074951547225257291816640068407117106725120737589806907811616413890063102498568479467433866911161288321409081269943830870857782465322012249903717646545648166125876178395145539078767009729706822196515923761609125768107559661455384246361300771032254625485760482391206403416461828127900051999814875554404972688457827483911037421971622661044263430637455422698133325659674776187628194780062638771544698078376922542804088788922302838136593671348455435762948397852967619914059225595107760789179613761331343025169402765842394646450936697605007632801287233472275539769568699640011572622086611597005812187765186909326334849351339267412665852585664698742767827685911995774861066793468808113071143614322847181553610511976065958585974196792919684548192250641153356040086707011248785685229592229681562933494048924500436582678673609015644915599714399757961610600589441452110403941086844255184135375446505245519922642808835063024799013807032562147762669940508220189373784815247932352100812942628284847484935450751244942758960386274331191424299476663596943383342472659573980694922754574157058359542996121610520504159604984745738383414506592268712317694902737147960210547522693770671634082411238721921633744760338011581012265474138318759562662510107113379195562885207056450378076239514223508935750853224947821676503280958722762828759518583191867127550116431754124318546686911812619655022334402237615331407914591383376133359735892976500537607476868755283288043332675158683015871279007799384389207827371992348820398859824550387158967321450482797297062314983924666730289112165932424255847292709898943591300195252770408034018589363756583718779634544590397240725300110255420099200028322935695238020836648226643434060017652255063276026093953408416746897317834210597360834520912821758494659222885895668060767654730460617110366449664180439154977060490386247405032018674625732182481077779281322308628825086510971764012662447606878837820718784736674675603350991052564560310714661439441776172909150827827718009946111490209678653304475414982276974692205700590862514130701824194861524287098004261062615153571134955666918782823454794434286227836558870733103002525640684181502535276871389683365474116919383893771296297105867124755967315161711891262688171867473556695552310234901566018685118477914703368507279488838157285968439737794394075594917506350888359769316697128287086949651002184045854562357077700407247505044418159874882415807189133661985802509127786708135168583365404991043503668371783348593205791176455782015051184970394477028974155101862778195201821737528153771860431077090203422273621124686496787395128113104116653365877619094907616364918616978321917190913016473997950248005969456122956340945924776348551655718816581456)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [696982698705854903083654755735878830336520,3070244840157428127491186436664,35420847241015636306489,4316031303732320324158857435616023886352878099536690031166,13871934742031161713619331778801004199894821449,28383337861639954922088567468738928691870169775522488033794967711588821618,305893359197109194732153460,251480184924657265232095861,11329769577430023807915441255625417013914282620,28383405307589790312931138943162577991188121349256278092709505409280289405,3109858921414632362679431146129,307092543171918399801240225,3923664548206860621511219514746612298316375035753045797540,51026168232916992261354287686287363722432925940181469530204847,37340497948865331538608,102809362418601260541575790975631582770898964062684996415262820527481903451306799313495204026173532853,696978715322243494070692391405492507028150,77467704946768835133862285027147485262898936457911,1531978881636280729869027384173838082717936118959259434341958594145461459741012969332585441979,232513653047101767890731065838241689552264455931181880139141312261888636889901,8578292682155785937251355660197735880873837077847469666217243513008989763986632606668502734744382,139579116047406249979484643546706714410000672140095,15603764203806538708992733822710367435349599359810006675842321512176253867844080413567,232513653047101767890682017001467921347729459382873458036422639843929217575885,8578292669720944409215267749609936301190673870737046640741815343156015350972422574020431941905362,1047148402192888875799861631566905347937989923588398683349616733155922055432142774358089051094,15603845732292649289716190057831680314028877427008260063358493587222908530755975949271,8578304910837089073436486532004766237538182686837621080286811226961982078475780313735288801111027,28382933408136288573786659377287132976115688576013984953581495980982709239,70273240140801772281032355815547125947936855973425829487849382759105491096344210226071021983244397564,147562076527502203267638154038152932351]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 826118065118643407905570955585049401804406614713722758407970738997593017560322022903516994435254065762205150234487182974557927553941916665215945771335605031503854675521317881616745191173136344990685924677184196439651190473840047830469707168531617401595964373556670133634720730505725957998994854908346046558709844633562944117793641481963868025649819522642911242522860216535920162089693828644847914975064341236260716209996817687967027517346865363371106973310410550582649944520329499113485817993634314438418108031393045968304123923886493335934377406641635583082883670489607893358415879997896746668623134081634537742587815686056178290970137327651559888516188795489701371400765595688418048746798940619357515119478492419258232574118809216943386321434943425007229467130638444122691055490634990864912566137209618088021195080286229281096215407974465381063059603593347867996881032936011881658338585030204154557094728778301367659990306009313970283714295211231205723415350688872856188468552022352722535082343742842678025203314560055434722391345646455119490498731678947380779400693289507347648162536100833013610874899540002635962326645684019754943484463571101931521260521257946017125575417821937446276141589107608693738254306020175357438121882351707741617011636792645614413572411399465635258628654326323457645151172754458409759731076057908048450327707941763174677205738874448738651185242354360830833416178359449924563156821728830427991056629178244736311426077466128667514255892516606084608319796200993424724600929882925504638658308691097963531725738007784792030268878230330595684294766625418104591658459389376766575638142079056611978435567278777472552898782825950330790324295015548279289888161173400529626841582940413887120363138974543584593613072008222398931407465893793229174298773350016909593452682052035379573489565382151972511009220524572814635562174935499186530508797030798432871468321273490910971152675676892167047845968399045372979604117179597830036640074473322526841921478825386976915934849840058017599379018818187633489431671082380752255992090688423312481170469749567964166599153423065600284941559988121467586827859110094166526229013705812551963513639654590298264948680241083956802754137962924996754027136383464080759334952985456243488288309961558260340614870152873817050496496764691103531995181727540950588644949914276591830184476467010134557824743908044243714028367487113230233930125442843806002605532875491693815435061247902740512247327020987010194542636578299327177184888720396411834705855753868447676991803215646669307285108616304364729794868530623308121179058357663372471542312938079433266302558387368610925390054420068446984143837230317215837551030098371971335669424243063050401236337475380885469558416376970617943308345050181793624454560341889758232636008078587338960458569478809331435473197794564185956077076929808486588224451466993497371433368189065065317011240)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [127825732793311341751158400178607563498612734328910984263323042731315052919257889453812744,272038565226472660842097804,249914336579042632531460572692985719989,15603727120481138135535345542728176404592335227539726739931889734294344613215175716217,127825732696972323063986069543632171914418763041558384677716493031120893634183894169038213,1904751846645416016329704835710769116481493343102709010033215523295847911045115273,92814810183458550925817421077720635084553332239782,4716002115265132163533176923081234977532608436029330992610742301200758513293240794481508361036792424714481082,316485544301791124148966574630169936593273831492762276733217380240302816810063355383459886599366026173094368048328126,2592649578920456398038943274961247330539097305837208103105416777006251346306223259404244328176272294202775941013014588869,6419089453584125080987185348162139184460288414311085210976469822437377830508782175563481585965999871712541176244606161218483038622331503509479632383]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 458539139593090531615899187008673429233794542246079250034303200740328076145848766521618580838991236973220414252652235772664911750317300311054342552609609897032277802840855772200228639127298320133172747028549076282292923668447295324558917774291870165898365081197395456275448428693491051103601852119735253904420818743155711112401973417898095968837762383575378220610012020534667940551553354801407722341721074853421472228397075631138372579008513354828820821539743419137898391885018955174534890109556316906613551447281370089131329918214204417883101819576801148609979679968543455560421001643698390084724537852308612741981130353501494150641277664938693868024614573922478272674048780292661096055346026320416099407520527147821233548692842471859448457389309836071223516183036723564198282321856797465276910242581083985367833042904169707000277450181466464205628308049918136991389204795351235638265510916350559326325127189349145546758333907825897045244560946262526679565419768125493477855893551059827670013547181625530875050233484520650024762190280712203357373024363501763931039320401462555937331417087505315099017968775645928843729493231874558127594793302760023654196300145746478441059950379334890973037221221618203060039181431000679946466992215561222173342242438022583013888168448730978534544641865716866366797036427801896630223549699231702503077808635857632926643194666383154701604712863527480714349320623800176137511123354505146894833895802917693835597128028558222369230492785898403167808670342982186544643541976598056701251700485358583762798229165643438628974556224821568783794230706931672950475431491157564444981297329341107985600423104499989093567522045587509252005108964325427383269934511566387456281859367483281543222727179253969637248446440223212130591000445449484451135673526948622059667119007247711137811897510961883951293801118904467515904086011949608835103715950998197796864403722049132927373306267945120473005556894288551340679021554386546938870148062722764112758706451992500925639105416649460631649614591253343064503294361257220141025399324999008085393242295901327149381309406827443206536900429113496003902137037491731441088559242511626881270298061732046234983593296999739331685303296262960829054965529214448184412820019663931686890512920189275005856027926178857149753291604207933671163483073346569669161513677595841613937466493230228896528488487423242897076147674034494477127267696116717620961914896102962444399928672823463320711105361061005588953326906528503698895615216439811465932427125927788015969444665119395668576038322379957907602977260209156287539564997713804117512417187797198645294322405350572530859904937286152465611343446984227598901912850886374852685500533849978781078780073149778664287295109979809240073320992730131244194073558711770216975517023547373753235202191665261488811996)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2505874764828293120124231495292,3464723423825230716030031116148109913904230535548681256592517767114452,10385851542738602978499239236579055,305894244640800547561451249,19797890041790804217986280237182708,34536502762275232362229,232514868320676925824499368554627543410989849914528037461471768259416434847479,374785747035486605189787385,461828554846755158048354043,28383391788120932618558249166871272627429966253107361147575848802930568957,3080149569840360739476366962430,2525695107773648283055474552575,3464703677770542861556429264094394898149248398139811884880305522126593,3783299521305050719057461849859,7871280268180362225164398689557100546661639826718425558792,37340209683300512247562,25975898278440523247372,3783299521304672297927547268877,299849025319003227543580430,23041778062448813961316353404710671,379621450331966117467991824,302263925118853128749952785,24339485790008722218605243905126162,305885389230764286928858900,232516303910898401510383809169412743614861703948035958325743095553147764911893,295005647258153567937769238,160191284663678515975019082395018637080,37272306354354142867972021413906551431710042631962,2386996251363792715008245804827,2387033729982698209564119117596,2047290269563023982544946359766100231892771,22433835080338885357363,30587141450182345047178586251833140,1904773560974986262867027502229715023000461188782905259015213079312051829319053109,307094019487905049405665079,307100807313368986607202104,35420883269812655271738,290175847388020042164219708,307094019776269566512967486,307100806844889060970704703,1904752752817212220785483060917759518198858021434408190666875504463571686072954688,308310915688318925056421698,291385954105731089848119109,1372180684819442497272825114518492808097606,2971186667866800910915966480201,19960089892662723320120210279313228,28383391796350062416831181322430458928546481839730740621938591015596109647,423142632894712304760729424,232516304045699780551537064953240699752866594979780971092481645963415263293266,25962752060549764262578407898853203,2258260159570221889776610586452,15603904997033076310742164870711828076593889226757851999615226534664636681565873549144,1053714924651991962367140609291533174364189976364363611,25151445730569651220407800007077724,3464769509805131771776127564370850480546179607191005580880083510275934,275666523384999464892772192,3080149578991026780494838083425,30587141486457203185341765692731236,276871759909884336914476901,3179184782133839161700247711591,2416716485631804297076852043624,83492843369,18421711446225792648142663117890303812949323627,94229999468,1399362062912337288984074529723747890737091,3723878398533368230394339831748,7133802972878188485,212796772756637965832400838,3464669120166141984101354012849131223066439627057704234095551798226887,2525699946428766116524559085513,28558900518836120726630940724342731,2545496106724847510302084968396,85080896313528341826221234811581738958,170826163384637491978709303207789998032,25962752060549764298607201159262161,3464669120166142017029351589583143459260338411892203757763512381648851,220051213172135061398171605,24015403058946036005546128728764374,253902021709162212166840300,6419089453585260910688292419196224704345519988497674836584508267833514661708171276733744870685136044017265495963674807901565536838796572388303482879]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 520621432605660280443654267762270436057738379461579255961249673080417977542025963241721403074599312339158366081733293274063190492732391772089980875053896916237832952470669451407832177572310728433336280326702400463089485267198434006607065615905650078935003428674090833058367186388657052799222857401762486429059440078407618660460876803859548719321039628794177976575061959848927351729045135006042913341764908007570184053403221186498815318737647476584994683661452303368482887220731400569339947308260465489971566597746633386211462746750268748916611222756754664707898128889434664429124264085144858153720278024376686107332179957836053925936689571759831135406356452445458699735596885925720099929202665271356193470034489464239778280032318200812857460466010576614920845425521059365066934010581308815468301902457820728413569704611939186596985759208037337714705695864856212736115940115232712150931001686595276271044359698801999121574388641691898886495524058808784401379019491256137535605691441867451163201730354031583200931816706249964150259606107745935325099810778697271923166795706506834052478659311321433613336921907034772136011511082861495353470681720379307503256240760355550449560328635080481904883140582234146214954173973013102077552798491168193113893909892989327022982447578707018455024401997917504446936479027070822038986475472286664050273314444953959669953514272254361875912973485912257074869000729071402400241218502633116835504284925378257026785100849534920027050833322055728639127172331813409547609093873037856632303084174086051872434426935969072561844247866144034621107760542834694052081248693823502723269243277207574198335689111436932975864845748302448681309555703930337975274259170721898582633882241624215579468174105808516517365591851004547857649347735004169129082067936120839283523873817689082884153949370704588273665266594283010276655351836930683060059905988847826828476414365139745578938663390189911976198934355677326077471465328485329821280787572360639675582976545094733515010103795165703873066323324635041310561543900248486470664963843295814734036965171027895337759186777397708002857606055167892442724821537213434937574971812252449531524721110063979297168246096505137655889928390268094409484128927630568842868366241856257293922223395575099894110991183432962776503705937501796003450453657359671727243694674871253796375407821950081379592928763289946021741209763861856026156771342201628024936452586364102519647943548950896105276990715854848929426216270784332669418272464313904989211726554174472190376236941323399820407369667486554198333639798366477948390239077962090646831191229523141627228164302401519190913152926685763398761991261747665182666543709606573805162564202505681139874256932897235572270262600911819499928146116254115176441325116598839677350831216651062870847338022424960976146548263872430690426654381829765338969160633660038560839480550694740575218546570184876717367868350454428158879928753658823300545625499042991728874679086993670340314879140770712098794161272879571012658519003345148705171234560707836449227074406858501837562961327822928642004248633124926093940349659617719138724094192468430723277352081703120437911625176834742517952907225074976)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3070244840157428127488770420752,1350402613336522240233946066489203585822738,307093872184388361979375636,256319134397628254940508181,275668145617477685215932441,189999819239061102870301824119226619481616599348564472628709572992686745577571549448450083,29856974723800339592247008747106342,127827554275169116698640757636219744690389982100671459537412260354971545985465241754841128,5709649634590590509565744839937122076371890223,29856974723799454220641849069547569,28383405261506622798688054136276646229648253644934930252180418881295134772,3723878398533872686337485451319,3070237586159788581946303754296,691528879971449522330355999681588249735226,1916655063575693999298098441904903649046588,3644650234838854613822638239806,3644650234838854561046080106560,3464652654272339214621836411743416638034283797228263056957493724983361,28382434543799404654297850560987059271611395529268161646660826115002806369,7601540085918316944759636296580810372331460348137475092580,134471443490243762224105332146567265596027457286246,3109815400085126236027799548007,3109815400085126236027799646312,285341177433676756256206953,10304058361208794047365393947603060,374793864827864733374984310,37931064005960353722487,3119687488328099291270843740280,232516303910895107488235813843067812813583932554911708177943315224729563869307,24015403058946036131662312263233660,3464652654272339214621837526922255299448850161944932889001418205376639,34683914569881133920384,10029420126856197051742926379673593203925883044783643111555,1904712939788749770199574970501818209998714453381267220870471389245312643096588451,2379065190195206720213158411405915279709193005365645083637396641412693760878227626,3783299521305122741461758980268,85080896402679366139698865363563622573,8600633083084024112648552952606894,22342886058443299816381347373305859441014822610129505114577016976504399312613352059055,295010370147117773816508593,68297711498068225350641473978786280841408393945798915167301812,270822702007711306288640181,28383405307589187784787187699589073378520734144737495496586118734766059703,25962128094038823589385652212347064,41525138944568870841468879932210022970496872898058066007188253631966294207,3723878398533530359980925169856,3109849250008075445639591145665,114733543529616085699821609111833225918938331033795,2080014525801965701904715870424972638728391,127826886393809089569959857924297540201390083763112697068723086365732633605203025019711694,1109328481019049873395005075663,28383391806224294964228751901849772073543095044149122706991244678458683602,3783299521305104727055732289748,696982703330798934589404045295049543495893,10385851542738455350501252860391638,1383067061293505664172038543854436812239075,1742405238327671958754223921191744663630193,87700089964720357892648279009157420113022189220221,232516745622671170691822364475205345406641352084712032212529612389643784728961,15603934670570054149473810194327564301820043859361186942849802711664590728838951907809,45803227359995394805839111788548092586280035545227514514551290,1219718900507301808552853236701381310034431]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 7819854216582932932820454330089022992786758028332922441528037114398348541710052410264702037845830790323304582445159307132227854632235679176983701410674966334348249416986854585958665831631653147208903691915090526068145536343955613282842926376456871211446218062251156187629872582933091950210491199634184370797174599221066578520951381531219433726124898148374871180660798892319802288005249131187182694588975192005446356517727875915865952727067742119544028519768014963569432137665894787483805801916635940010710408470379132342955046731312692190171140576722526893035734416915014137479633931073256027556239322211302073538914185626796972427344827740844415544989700743628618539450011165730376270035399388743899730242006782211018293058662698452289649383571276917826607867192482738686326744729629902720372911890587773529305727700918326467623646071221916431027787447860995854823950142160781189510037521191382688319674089060179243766493959525474815217886740977179984205058366426321918458117153849131421380463222253001396827355730625249066769959169706574231741406967956331895554331558359960789996609799267377147260042166436782015061350834316131035450497822668901537539227018132464733529718762576799751176937066529994526537428319156717764708473449993359166815213420700026256884863910510221874474652156518055986213006382797621134159092787634259309290998816533222250744351137224784596918097354800327753359983561193895614136982205267337317658593036793621581184393078121116403694710393059600228284057269997206130149200061996128472178074028526222684737872136153476232160277724572922777325327380336244352979589515606526703045173549523388535744569389125171842486435090377168753104879025207321004144374910841755291488176439837093652347202664432872503144010706785358166360794675848144622957653188431972982960823845534268316558974577230640485269215535468313863980064248528331227776817325549694300445644979512034419108078947485394215737993980489030569476194121196394725308879935506943247294742585001232880387987518365200935337751706957409528982103961004123644736024806508088192815485867087426651724362167530405749465949612356533481386099722799395251098276233413959423942546493375418760115578857485130204633783841301101145508719921973121176354705995656754477978702381673049876535144140937503211767834382888060196198441341560221352958254236036680312714067792942348784450329886134999736685739496072437485343678624850988397437942473667916539831165420810074416564390650280666234111266352621303120747693285466698014176603298787799808987901075490882372410963802725983460664504745358454421727542990711719479056734274525931572804153418715116913635617946024273178208362257178113813316802507461967886685767889144980028557062476980730654844950884403255231944675170400457159211337750684397799156625187715053821812452634169555564958172091345099062235522720087646175810585718847495980677402098354310865730626602139254467805259599712073797517579622116221316283695043160660281261996472072252925403470678164325959935413889483029525544670499943289838355623186689493879179310578777)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [78429725772089539681106878219762545220,3464652654272339214620375846840847194614043416726696699606818420306505,9637101268394529504003187918070902877202292832890670690890,9833260697625363277873056337546142452705491440530171769419,9710661054356092169204391901996346583086796504841241670220,9833260697625363277873059664168371317776295634615929844301,9637101268394529504003191244693131742273097026976428765774,10029420126856197051742924757021382028208690048169672847951,9735180983009946390938122127808522664953892136710421230160,28382434543799002846170124418263603311709783015406288845399942806920475217,3464652654272339214621837526884142344233223803676904971427486961381970,422931232210978908034000181084830157036382523017351162956014039635,422931232210978908035159999526843361727250520043030468845542224468,51627347682004261234760742128443289568208477837294334305546837,3464652654272339214621838062167367970611832006814981373479330729112151,1185383429486827657373745403664289923683284717849719384,3464652654272339214620375802266583375158426477265779165277170583089753,3464652654272339214620375489996252258114860367889005859029688900530778,25560142326284536798609513169396996293889408866589395979414107278590046875702746722907,232508903782801431315825626310071927986394604779095130098506497965353152426588,388084079742191779422974566,5709649624620082466966659937890696547546346087,682503001572714648473673568071467831862529533382931048,164844069010805937528557847453176017562,51629088899272223812027666639884952129582316317334654826754722,1350402615040284268275646059953129719444213,1350402613336522240233946066489203585364728,232508903782806368432565304016335230712733697841358621112451636214528963982080,2727367794621053836047259934312039371299015024423225834140744198638462444043907918,295009779797226828402897817,24258613660045477266987791581688806,3464769506791240155505544743179242978037835159364801596839772130554855,28382434543799605521553381106868561184416196195371031877473561003985941481,57052284140256231302047665704220365379907058842438933756687345,2505874770141603944893063771124,56377825827973983319029,23193218697639882826157947152445880567138205893773296674964906432840608228026800616446,2377063716534546870547856765951]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2822598190005653539223869722057673439525836684462069229913253912987013279280937437420285658996736021766444078581468076740119205274955617691536384607175078077017512456165183044845600120936101995122389044783672033766836986692858884435736602514613109698208079946775287960626772282191176579534529745904179481924907103933631013962369669670892987891283978448420062859512260207295677694535007827854615306690630566780019665064413623427816457990287994775147072787237139979752386528198223435656327346868224296573543019666533287717375817240028723009778405957258329900444531412831585822450390540129251259061488284330445479503679931274598736626999312779709655825616904767973946636002316143602342412560019052887615605475406051695833135647707480932624777584656563394512787808564995165282574211009852793709729465348806714616055781078282144577992449207542510271711496947053254097116369222374196111923270360487527126576809186478103119465539800014064503645116265127908431639507742453897822052664782804699108085523124584436274313435685806899333897227957873402316520378740533346345526234891433635334993186179012761104750230028026820988507224035410443420496755662359122721152694987662544726092332197190496564246063746177186211585739923886417685766570899362575098778569401556806142487562728287252049396609548253516286352850232093562423811031909956670755103964049928521093793413950387995483906903397854309443952228558163543521080118603046490063830234589461255626095778524862533821211192416846534071131839158163096468711188192273778415958634696767883896952136865362875540310371581810357861019064789656699861305500671800392760859427758495970538609750832009722405679695614294062973692774815304166402820118482340371845853149931336770303630057851902098017193145225657445798986900041821979492054105239981905396023088497528083131529852358117095690879788114177834494549607974383468909585534268663927055046368517216105584858318979086663494123150313195111408102763695483010243000571258394832763608694174364333246415029818778936544806279904167968686211336338041038200722726104993633843146017059364126213393776927729725774610818027523720767372577787219620935294752604266486232813908310494828868655215999516077304974313274794214671916472444709363264519834274354277878016913474021661550301793441331055192256512348478110755168919355614206272673993216444490985577213823313586906357478954214272652640378030626488086269725723669941042036536407613334678978377169650717829368762511162858065745223126827256545636379565269857173199244439998446202398060816471066638095763752680795248476924147706924757671669246289461983975815655057592816358841424514297261282507253603680644835178551049787826329331685047313005519027907685757488036101455817564190024569386529640912616561017945266166252003694936068710191516388047186628088760034726597085961579209848495235907955163814579168974059400875096442474347915339730900672240061922579924772268419613749049839932841752545496174483944628683808336)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [232514646898575705731548600638575916655164573717518320405125678644698404107265,295005647258153567938294786,10385792179650616966089245882889307,3464652654272388263464093086057990633741625430818719760479627849708638,2047290268589171215959351938148564635235424,25962752060549764244564007510258791,411048357058066157857322106,41525867169229494569285492749603242434219983536348311643757788553051649234,25151386313074542980998493984044386,177062675570286793714136250639748706328722490812476658965527556019812527139628726486250854,1307933271906381143139085715181925246972218397557201855952752737414699513615584440802700342631,347239639440480537404112058000539780662836614920811882,28382434543799002846170118937320182102664004134540293506865906456748766571,3464652654272339214620375846840842541829102067204625672224842096784749,24015492194255642137883793501074863,227304768017763045266863536,51629088920224311284803520785479100854285000852369177626719665,1904778984532853568258204570097213522295118742860847492456928895718723602277643698,1916702915783829464412121803398435084121524,18199324637372302392809303040918930968256918966,411056768845427980923712951,27585225980556449277329382641677752,3109849250008075445639590819257,18093989320935847619412965905249722,28382434543799002846170124418263630540280987249495103359139159583295157691,28558900526089675608296524681819581,696978715322273227601225777172449145664958,15603845733199263013382871024751669532101152368092053297769687666103158143542656677313,32765309057824266597827,85080895838113426231216180445368464836,383170293290880326385095103404366472040116806667384264,33059159596418252846540,1904773561306270084221764287886501844691462806145204474991838424896303607160157648,664292329748109851069134687919590429308369,232516304018746408269046971603542213757534090710129959628068087388030741951962,3080108465919231488580385453531,411052931922660649335403996,664292329748109851069134687923989281125853,6841829401855148226357562940548738926281712674027780322782,28558900518836120564490359022728672,26043881727983313431868122499692004,162184315222353895374032518914072786405,696982703330828664489175043157039804560871,15603905006079333349807359306030384852100386008779575307178384107256315468352475543024,3070215825937757376390993786359,26861594019615182009849,117293357210999854917371566770408546053755241870843,274490611761449387114373338842778416639]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 36801518503116123906168697346812733106205261350273640473501968722399700392446112768207666597220341532488372953831083817343282954468456729333450664445262867815940587441474384561045298358353828946287917503047709477795184413174178977905233375177527557317091465816663421358467266792453936198261283766496342793315617325016356252461059417744084902312712475455743549505813510092293163155280789853138859159338402386855597050919014621196884783734755992509264507587574722319116818191373501185686065368627863238811963676959815759028573641275017881304381785877561850501782935233732347468394923939259924948022919061242046119638969300349657199228784618821690325199323044827623858086947923624062773626325880401914001904714391792416856119575448979582128425215425361684463945848536124215597271403662353544927096900553930027908465485401782661015614389786719748668806051747644417820466063559312852779428160368547561689324357957804092107212081676645578197581324101821713033680016256164694472009383312754463848234165241809233266289066100662156438182724341138468451833185959169281581541375815644306044499099144832865220284446778642714058678179007195238271387371451817575925562069407178487298095241352754224529344885951666408096852493578407141100163181410476600161625043306450715697128554055257131908870685251870789298180666614014482857488646404839359418778347149643320489129533121126174397870823426537167295070014704623445935460739687163138458882708826237428665348073793809937619769913364736321314038679228810917001965833746285919518484512791405951480369571583832070105443875937377869310708399336182158265915542740691963166875063626538437193983039074280674619275270315018124574138173337858668982378355560957650549073552642747441387110613811393372678780905655935363905919236860168918237987639851920440019370597286260993309707007817376157671791656429862027902494017688496926873491917119854261993857862711782505415006238231629798759807092904831146146241931135197212468867252858455713914220962577845293618771573891025204040894071756746031044898961206001571525194115669641663983522466763627577292299075921694464995569936476051730448441906676791355094566450680027574794794848397926174643708996584882067261536327499031652056673507992646429918454886667714069720301947725908936275329629135578002749323949171145345169684641798876323460091733596495235764177694218334098007486337449051487849317679463384547043229414770180862386351959724809988579656590791608783239109830887854849449127132788771969263543757011401547041174453521188262212397661855720096529023727911048277117471534332556564740551478049879803043812838907423936412781260195961284744722734459569708362461522135850570563897994014014520670552551780272558321130462889296182106217831119144713704345707222482420770187631821808548982951365543215581417719071297761880373887858813167972703530902107646838671284850308340116433229011757287176290347152274672421131036417463900516234894136511612365200596329626777580525298299534641575545151328196356044299446308546383476166192)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [2519868370707783213848220802730283446268916002616911858054703561857861949235344898,28383014287976290025718014903485354526328551692322704751961937906143606275,26861305789239030298116,274490611761449387114373297056504296967,5709518932262241315602464264299583217519506953,1904761800730778255580349241913022071110514353237973922098982341977368762981987850,37635321559668350367243,15603949490144690992628626834688038402482111082642177070801870269238958313269917300245,302264663042668083249231383,28383216487576293655516474906098376502471006860919145476006219901349672475,30587141479201287606885084151330333,257528946742000473761560094,1611744786582818719647028049236133305005599,85080409060282938591216088701417207330,1904765417466436754453793303233977393613149609128365830189643677548232395090474607,2337507670653596743769121797752,2371654497589025911557160868809244830152268804628805016157763453833380814052570750,29856974723800339718382989396686464,422944492196411313280947016192134493426225254797616651002090272387,31436566948994058139270,229721734285345357396653704,28383337879740505199744401203888346207042988443530436988603706279321319061,1904778989834041809540891960796239641600320377703421305371592274829130674434127590,694391144016240855635974989594104055148144787106953813999659639318897531618780314101427418580720934631148,127827189972873348126055153741290912040105645451328492478354709566884480281838343661991661,15603927260776109249318740206404864405994130790293900942633141949525836253524732327671,212792345033522950548272890,19392221991896649270731807992035067,52585205774709905107346698111453186467414293970637946303047739909206161348560537318529471025826642112140206219268769769214896676325944927579621394954184,339103044699874100720938175313336265811198313453129125175865721717983194442238650697646769766203159560414604743470160002696650506838335073432366275073301074266213496789,65680241848430988258780285234075709589484332529481303961749686793182702078161491521131325876494904726036068159873291365569845127201823230845286886586362,2727415747845874621868564255831691302758351133628270267329164209211226367464945663]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1639264150756407835806863953794923189183621815746676291090295041595090594981365721391364231667661902759160724790504231485906025427197991303431525722136622608969203569858654619852321457725669984021253266500279852993915483056072510192016924693878139759258103518650488138804239532205526169503750117011236797227904398069793753087375236039346308416130955753782074322805535747799484202081405329213559221564408473984275707523101848417496230969413709416734708267466762408909765209729091715518300196453265010897692239341920806019192737444631381143508715773449287489978033336027514960149770334177105873757089940821102393709632363023684044880701266798576895405212916457613118804250805047569477453843906735984584954066573009647115178555775533817652331679642672787872718810736875261160795643203125204380303027776804221128779996274279977500811504017365623729166297067609329209812933112288261702854519832071942303835104793206732747575698290268362749711120556972760465515021994963197037002568318025090318625413334496904274405360024775723560182690652574871701191738599130215015520232507425320978683312111426912759791351389562803815194266847841993161989936672001022925425147754910504645386228168305218282789597591101817376238457090943421224027673694626118946955320533412229383723571502200407024197850792776794777366499799761658248332983519810374895458657008839152518376907428301520306231397064201408262679850943095130471123769278222879394162634048541536053792182025008469580666528912785375448074664250380838837662508835586846173478702306670128750889741333748062754338654826083681789913027583819141394272639928096732157661547089864055627955859920757318738586009139605990705118662045562624953253459998774137811763004018645901530766982965134802168839922326189597756426078888243439237772579099948326839817831680604505611343466233687252105088477206757656673900660144513777443014132695346170768088226872994748075127201791380346412839948617820011765161986912961980396910616112776603583552173379836243016551602346571837920000679847374063925752622782285771995749111934460118453293913608483032653479761328752905736545175051695879772710837007421402377843210776027097555323181518240450923857299256604868175769644755433763708050847195148998073112643937127527102834027614625011076125271336236805897440532565318108747455689195916310108796914131619360484984817647765850420646582908327801583143050849777831036162538064986537144876296272543128452689843093566394258324757297334238850063514154534483295562177468614303788731838303455394209347146751418591114361451977015282650435007431301374699096606682658096304817711655619484081582482435556713008349064269391826883854662977956622953455335705573306009873580642413590229446066985535928206702188451008644285689508151692133564288342796056440735529099878600362006520646605731528006378445889613541871007424308872745387153464817770709020649598260787507109885709471871482291062178551084818988731782894)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [22717170333583424789534391629166783,1188376584840081346550063736304752777739881094328760514,24096770406034376672897843399375046,304671740017731697280596167,3525793483219698919139366254797,232514868293735081716666747824514429018250561376971207892458696457483793119441,3464771143457393031005253610254392778468651586274651584656965557467347,307094018911567442941360340,304676167236309387572984021,30587141469525158269101241248266454,28382434543799605521553381837084047619592512737242261604659890169049200869,304676167236186240122665198,85080896402689045958151245986260302066,3464748106393590534120663440685836975399292829702044125489040515315956,30992789678531565876379096182634746,2822658041669001642295201642747,37486918606071883741437,307089590593983898610055422,20446402188776193947598415417620736,232515420487362718296071022194317441354326018812963270368464254421628917561601,3783299521305122723869572937987,3486222926243858164775181662471,257528356446190115055909129,696982703330828660862397584313145031964940,16530282385046878009620,15603949490148776826465926848474725693647846011661622640383010005669884255311766665503,127827554252938845589533358719403909681856494232670003321639021711661784894509339072444705,31436512846421143697698,307094019776135425557379363,51629088827436495333939156314563558194793624500453332338260262,51629088935190088051071966667884833541299738973645926866794791,51629088899272223812027696550111075092464367482581728690616616,51629088917231155931549831608997954316882053228113827778705705,37340155633507915413802,27747164064665387055403,34831578539479455086892,308307963849053923833493805,374784861591768865961195822,285340291827831633759877423,2931588309728621241824291502385,3070237586602492414321707235634,3070237587045214272090736474419,10385802025136883935279261779671349,85080896402689043596968004551437170998,10385792179652536075982462998853943,85080409585238432431830833708703988024,422931232210978908033643336489893657853316759331838144712741632313,9573941134288273868821874663766330,33507134947786305012361049418709307,8276074915343749669611879468185916,10385792121616569634216065396291901,422931232210978908034713848491313786844372810938064657254009059646,85080409446566171357691766674260015423,22798626846204369433636498041354560,85080895838114635157125884663571364161,1372160081785507831076795105509058462759234,253908023169185266345754480522927454531,1904751845761857682560466985196310596263712796330533049308092008580852613917882692,5709649635920062280547927930802245069903411525,307601119471164943096706599053745831103448699565908294847309430939020872071494,128627310138182612593645093906624390137673543366984,289508605662722889594379988868316019305696875565039673614577156596128877033801,150910660243705608583322929829015011349167412590922,927922373769325798920854030200395931908882486769432907,11240882385322113649068883039246676066158033229,4090226434055945436083524843855,85080409565427757942148048539995781457,7850815194895731525790035860021832720237738323,422931232210984895442394175544188309782913260597988219023102523732,295005499630151183516186965,127827189958060100015858563922556406156037303634951762243703972398824866844425809774426454,25962752096825803082440887656823127,30507259813713887847962152520694105,2268149173217337386396398958938,2831165460022462514675860424028097804225373656486149379040604911392225175232362846,76734430544409790058003468433990717315016251138179983305029984,168830292525998174800793555721491790177,29856974733472189105285962174609763,9220594748201065690754341472882872787764277284689910479208,2476177510334555939558418135401,29856974723800044444341829394282858,32321956572955123759471,307094019379952797156161905,232514647060351842588468562204334942713956379118935035353650140874977615722868,696982703330828668123036808334367241255286,3496097431305362715747455646071,20690415101969077589014306567633273,85080409377227024261376313574648887674,5709682305020803779480903030917777187635247492,3464767862291019111961371510374786069511062889937461534645114998012368,422931232210987888597747412876547092461561354776958211292389390802,1372167387346573695147419198929952509311443,15603927252638122231692430477962523123126570081354192163150045243062207559143445543423]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 497625265272708554967451144570684648283391088747902500000426615610585605321070866577300610973842872012044969755661090150906757012641880625240689651064633761313422202153895368725080541151828685181350549510408717104701157261924961166704183335250886206242913219273253266540285072388247282390075630816250029903573467589206218836861631422478911486596736985093483100381579699677215214399302842522376014256609028740192460437126192633137726357767169460822144594177610039519842479310508219140423020085041762792156590904897596874692195917389726190347167511983788142854635726842932987764207204820440375292798885306596092847620845020197989974056881220501729353167352239489175457580768014270811150570684006497616098245608914353255312061441936995777562829913003013697868420175280638241391045338775591582131078335025016854283144675834301823564804238767896199171391454802309807396195618965004725236161953925265158462072446479161137760377801996935661732005882816502435369271833884227452859632712216570314888944983905299773123492495207321846686947378147862646624827762585829415456538642267947979631061937790435232134423546620286283473022736347589817627675509151856075537148832973039102320905789905914407063224804541968382856871683766237631445741260085322601523346815212521856675745365398489334239446569897225124292115923068226341713499661210951395954319539121438679370411106364265215265601646073391972445018449064743643964754304359116150401119198273425624291460914113006308202619284140158471715130429422261984733308685377341348308144918287593284712962379718807773571413261083594823417221322364783549894045961725761884288536553651088046493996151892287038410110721257302132769864544570042309473771595328082401785697349893400422083939554104859640531599026076404667624642153882324824425001376252890868063817677472000176046512795568140112829854222697447124783227167409796411952490744322909762935212542520091700061429305137794649233216893279295335293182257601136057352911392343620032932199383899123552712205861093015153510751799152469714007796972449857996668798826554916803608930091881920212579720977915465227702517371613657652849979729272541675876033497999152479972353131510595531476946367708112725116436133285655852031722641036555633699620233586879725949569828226822430455235205178681800432415875489952204326874658647658630465142504492535783057444697350450986366368716880590718092093826828638461648645095836852743418631896152419205113927464819166981124406995103557879156027704280356260792601391807616281182446224047379166906900531347004935545303613480211058230845470906024407789453556813243878481785530782810079975705811771606245372449169428245955312310345504058455871304283874000862195530950912412545422221253601076686462381100781727196690789376014414652890971144228899101305145356208161090463386442706443887157791541552526494274387452704233927414287598961499443889463808514958009149852720812621326613109472373371930942397855393713985604278717464296916309425398919758420696349228163332792693871462123306498705186623876806817641282071277411080202641469355847017797499309063483478082830963614831858020363670066704904003489924342952860677491682181674317119442453310238728630340961)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [696982703249530651722115678337318379862545,3109852884902137712962876291602,696978714916565619242009948898823781759533,2248670961509864946656350574660313175964305,51627347682005357494842213484851892680757730538290403620076330,6302196416374758004216636139936109429636279918833093753727,37340155626895004646272,4090300179416367618607614835585,696978715322273238481558153704109838973827,307100955878227854523054982,232516303856975213952552336274386233467319456406823490211188600189964012927879,276871759909884330202282889,1941308821377711254501098437514,336095397918854265183124364,295005647204103772118825869,307089591692989750500965262,276875449258699078823492495,70455412472758985807693058785398700944,287752387290192793134283665,424347721449246442880383892,15603756783158852546012022699851016956071837041177479979693256028957106552759934434198,24339485793635942417332289520450455,290169057184637907912407962,28383418780972065896854429895357417128280653029312909610189601840061922207,15603905012414142685130370232565086318867028056463319055474019358366037611344967941024,3464652654272339214615990985106037620843090342267516941543402314546082,307094019379952814336555940,3464730005843460000853103877405785013099073293754162302337697715239846,3464769497952958318424505395356530678789861645754570995811274420304807,29856974723800339592255804840262569,3783299521305122776650426039212,24339961177118580614634365438311341,274495966981185901733040030688575142835,2080014525801965701908995551081076813118389,3109852876342722333381017648055,3464669120166141984101353879033765014128432266687199612977378014804920,18094048720296773344646659597155257,28383405207203968070810587030100079363219333234287484568876001561714539450,28383418776045395774894546378697208198073050262962908156215807125738142652,232516855457414906436080337931142169969699441513795048465035333432958717443005,383170292175554483747653374970550822780598038802742217,85080409535702692103018822832827579343,37339579102378276305873,41524734596379705726102840366791841220945838979990719939583813697036237794,76738991254134389039796247067680256345210323833075318873897959,82962075586696629086989793004388650136492626259668670928927727,301058836564314606005337072,15603942085787777368456020879838784500759779969050701675447916451925015124888861457397,23041778053987071111786897221499895,2386991415808124235677608492024,14006555826428095419675884380261923514299497465,2139382854588404916955612625914,10127113704334950619196780080748165732237146098005663562749,679625323206218785480620384291951821918147594319277820843368659967]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 324931758349599886660648687522531456772025847404369532563115459417420570835054542568577107694918498807847851759995323375470011791249044820112824210285653796917924648759199889566702828045839992085877518862937478947551613164478312755964826113958841949616814355537439527095051275181245937151458364982285457087614491279972911699561679456980676883698912253683164054602363836017065924028495459441629316055190310332196187652480105039479517429719846331904917557121714832747564482632271097667688217156036745668918517676045201620607398057972391971438475901071041555968542920393262445644050171828263120452286090993507960369715919362263295645552223684758842368702211304197042555295233399496815794275133618260536633467760950181584662130804777228694090121577521382480709553898826796959957378645877260003281151121588148388771051012909125064690044400666038347516377641657589036571009334627264328943905960950234138304913902244148847387814705492398211271070901678802436684563424402532567228586261815469580679479995589838845002338840459252715284964289805286611871291143183772467055351280463768559732896250395156611501323438122776944944942255069746132664487522150688960300186027624608260592654784442722096293810171569401974740022878763117763358620540530861131928210531424882611669379549651701292452155745425681289292368695707660073446835530147149758235798698778347707574858800406991188097817386611999889563410873764363469445748481575737282422918188265168290889016893518242242427034723067136551145209125120957466986463634419792969937796878724769055816870168881456313658617385176348450007849248732919247806302024148076856489551267356763110322693601747552544444799785292290627863880661388520189065980743214679623439329354334116459401518671836324913417463336672313413226063456898246505261247110380957909507523150612236249829770596626553583585072738712728327586026908037544251544900671095284871758563217587416760566081564332052224656853092044020694722226180301993229714745018679007732808965992163746656942173203920510341265582216208369964533773341342657608010578458609382534663110027706572297227496163244400895475661837550306518305734677081446411969140759552754885546552530651369185885184120691006295128672267661937166767333584697912150048714768528261993111892571508284352668833040375520612222654175971445403606450709144271133457405731192362907234288029100550230424875312473949474016172836314285240431733074590857206170312076983955024305580029499834244164381099539831858179399370499434035007766269909193390690328150114550509935956332520896573333591074119281586425025338464453887360094037113926801695892726792206857439684770880679291674310020191183672492947939455828875221975321356097639219345255518092926287265423171160735979236448427813447622803914770199696831766624585599394103309455989632221780139774311426296426637999113901307525365234065000786025543829432664279402096429570658661309863670105541852492338875341699793848824631482634129047519871573888308063131009808000193287755023093591286477183202549991741195420727761106681455582478211339900660075439228716136)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [10127206492516678355341442219226154930395165450988369492993,3723878398533872699523302996994,2476171464524974373866021665795,275668147256834132020083717,25152703707364066454586232329157639,232514095230718042012889043917101715306396179780727071697402574070221093387272,2327604149306007803070068767753,696978713618243764615307466619274614717450,24339961226686310160317237124545568,127827432821299929065631150279301514637366186023469549593429783679971540969177113678494779,1350402616338358482909352967107745107065938,1904777178815207284642754037189884952830532121525823922352275315674278970734329043,20528274684314352480884928457850069,301049243176385011509771479,232514868253268829223183876404059930010933759167888539580451572303334780878041,5709682305019587062692905599635798232910445794,1904752752706932572109548524491554287983567936501121818538668752313076770663218403,20284846164660682256897749648850151,3723878398533818643129607961832,3486309972444771433794118925545,23319422840687685450987,379619974628471217819827436,213349856354515998466567698872810683635,355440572648317116497345782,19797969280834093634738913020624119,168167626293144642125332160143993224440,1065671462589152694146249770620076824240786870096936194,29856974723799454148540266781785348,15603845731389238461681181964231350128676485972698618204352852982099302847812123671813,2476177509301538271429878004999,19797890041791246993900453969018120,28558900509164714061609924083760394,23041778061239887655308564011531532,2971186667128732985183248465166,3464669120166141972128731663083283491715642743241639591935560840559891,4995971333752116876911113419877538653989453076,696978713942564244240671073714558177656085,37634745028551598259479,274495966981184685871136544758338829593,220049883060782391560125722,4103816290599479792122311665905450514641468702,9817617254039059761327089031888162,232516303816474404056050827292245273700133954837915728622422767131665338645800,5709682305021128763554418481198096366590901548,2047347425798103360846760532830050444983597,696982703249619783404944261748107159026990,287759176754980183470488879,62271816383842852411470942535431992247513132617744574866210279,51628402230519514024688822864937485571038885383371821486620153,526613085935828875507116063259050571680966502901979195494936526334,2466271567593102496904482962943]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 8094858750139683224299975019141255669723685881022091930122163357171966479109778435796082018963588803564512778415193101830725593239177417187893549747794475623168367997638812365812963562647814694270896209180366794326553599911047500442962523420322503024841311445045830458770992102497929557479423616285897709764515002199215189364504636646262586684939999767546785821077044234724021639139762485236607432389380413192909995522393118672612177182078923668693633309225905299633703754464620496047496110018449449203241922454215434735641495729241127309214282896931391307914775380042929148460921599470850942840160945883096016553795976170601448241370596613160019612853329148221359073803636353601593931081950275871182337235368757068393300449363148722353185291999723868540653618053015376732537360234105692253959639852480499281576912735249718763096600954657263068321909600175401212774218470053890539806526544280262891894396578343704544801328312871092576587811461135843331769832529991198534376478252302794870514025489122076050012037614958626228959676073472983162689192262693393258426250753969961797277070920825273593540962566030865537015996197316136870860896726953485066173521413520345669121907945360028561128414076682819512976077613286016877469349236774921177265173579912505232538972015694904080780528075931254789527660046408008989999645440254963545437235117602007884812541453808604406703576003075326045462539839062118381791212876869511894343475157444865674062795350204241521290575654673601306248245896439516848863206919754999090011065405039488795199252316441327354266866920585339682549657740117836449386390268234730689573745261341933875086242527502050089870232985663299340068990238649421122662313629509751342452119915561429952241070593106199683921831255482628909813046258865959387361843815170632969787761440643199993458858482224670022141899767584754804020562716591948641947239095261020485260093108517251225918123648194657585425864490436675999492454374928669095621828099192116718630947679600384883298139345223099405106702219087209524258241020254638753265968515743353402765447680458070028437177084153208568919881482639238943169767882971741596120341475869587564727990635537670102179955603761253449826677471518738901659060135073402190772553486725347003649643086246918467935540063479374550832900772599729864504302403012460957243659185605619876334253904349099838579542038031178773680793265937168469082575507664423743139142079519839891500541496558097507393014683516238428031132717236543066150849586930161644589214602645406833161284641380102251559246310684624743194147155779394218213505812236252296844615720324678043037367151100108969773392282549892139018354930017886497105742896185894740313456095564450231603895164163190631539311559282808502381199213901267658144303425803866126447255974245018611767334002394550543531336161675626148005699202355112061297386467111554312141041418086833290351394930589978855178742969113459950193222042807401801948912567511185934460694016782231100760085894524891942076977440570553770424139507724903434884379329364)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [17039457217298220089941770164178667458045918720,15603904999746953402241763200951773037734655238800838725076694651685397916229984763443,27585225986601521151314490605485620,46773717442720456406283881599269435939670615866950,5709518951538156872677786492638446969074662984,26043881735236867899202532417650251,308310915688428879440494156,422945294242954295226139572471264292103601704428766448870016302670,284086703297816961370299378606359153028301531000882750232651130345188550196823,3464769506993014756155723381945799023643318791149522033657061384830553,51629088899272223812027685249401441427354161872262541582712410,769311085983246815385647791417035635520166917979750014,46773449806549502104435078530350984275945426697855,6302196416374757927991389835982722914745084184351868894848,10385792121616717280243838612192900,51629088920224311284803509484769467189174795242049990518816530,422945495355570765355501457481379015886438563048941679716152033044,769311085983246815385647791417037701663629150146969382,51627593063896297697307696814809326623432149658890726550716199,51627593042942017392169388777336033407787142876213861898174248,51627593042942017213714411242132481610230132357775602003918633,304677644146914148392288042,275659882268902548737277739,34535655960183509008172,290170534095326230542204717,28383162567682959354239882746907923192680428336655370129515571847130693422,51627593042942017213752538153349578244670568707589153267564335,51629088788524379615413187542410366779820562562549855256756016,51629088827436495333939145013853924529683418890134145230356273,422933242379423504593756959632979562473651105998050846005189852978,422933242379423504593757008643609609057176713770772869131914886963,422933242207781008669171735932908142094246602355437864797021847348,51629088935190088051071955367175199876189533363326739758890805,422935853727305211413848298276927777386679404289504862071975493430,51629088917231155931549820308288320651771847617794640670801719,232510008790229278609857762629576018606860117801878233337983499175254638608184,5284572480003733180756460077938012197121578056629718683062037327560505,5351972346671609780243127615655561273805670917686070114264796353183546,5244132560003007221064459555307482751111122339995907824340381912186683,5459812133340212339421795676003639796500219495376232404189210794180412,646734918620276916583715037290224854669962471645043007796730281789,673062991537416213258194544211142462749686245495180285610308026174,653316936849561740752334914020454256689893415107577327250124717887,37192905966481294409536,232510008790229278609857762629576197034599777854321980943812382020935872560961,232510008790229278609857762629576197034599776961836520336291710509253212421954,422945294488315232982118580610813481008148724397191432128896614211,232510008790229278609857762629576197099941968482542025890484510487983216836420,3464749760536150954077007594115507257911485688732019790631377868603205,11329769548186845591843186170642982974847762246,11330085366112666417734115074087662401629765448,307085753671212168977497929,11240882385318543905360926997638423486629986122,645089414062955710541560068107667504561153194808655469037512212299,1372160081785507831076795105491464125595468,3464730005843607129408147530334214593428718340587880387207468719980365,160191284663678515975019053803954945870,232510008790229278609857762629576197034604430314675450958249397147592846655311,673062991537416213258194544211142462947763907992216075771027570512,1556470559302246173349432387543166850306922882655005751201076245703869695727842941166599192401,79750602642768767181681508059137482506090504954033563712503634,3464754688411942427570126000573995969943568460863131079014747932114771,1904721992009558250371954791461490399296681138657317581610072202399379226868236116,28382569432401034986554902664743188106598745366714752049484066426745962325,35418919665189675908950,232510008790229278609857762629575483345417880305080021292761431333694163009367,1742414545357531611648311370733974455762777,63079920175392105811146201822793716049802106059416079330721628,3464771143457515633643870353251942232293331780200811515533478322945999,1904721992009558250371954791461490764359852791421599521850726025615950122106929120,28383405286196422624907592110855092901269474643380587036858665561416974310,696969406425897053925368457537443566370792,5890280112761335682910494893921379535635907188572461922354028999512609992712316895603072886466600254338514943]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 9961556885213958334600061725589188192412656115711115975622092741571011472789745251395414505691771093020957224513421419868881334314072323640270365253445617805163586439387312746953587693192619776728268211476182759971924721024249658049347714764815277017815808311779062978324774695470149743509690505215137598285755188449382655198612561736820132155500228704377161938815717011833649310580911335701934919790477143928991448195720116685918603200272710427682611718173801000736185500307831242359310715491948102566037211276679708487845330051187452162318041365716472709520710527276218159695075500286104703417511638568384285587757559064201359433715752550664473601330276250548958700913368841264557480291701643523136113364714327082166875897386062144136850633872964407570747725619493025237449766693690986500181100122282282937730749599114207151409388594593826810136143575819591960530312298907989472636105443360784256646037484170725768488113511754630775873824898967077975755114457407870204805615797340736192694842694318347766043441373770414262993245665938058869120727239765372611262947557829238268242033614682882413886088102987439576389342446433672418750678605510165411852320732604641263811119075090767349832031714409305426530139961455415369991117303539592530389622895947653945189277533006435228718551923119957894853583801101722150576180918515435494477922120982718581848791753467079721786783213020543700375504199543621679335829581348273801489258275606375233679480380461110580624115412833229950146312625866250649110786834483601813737641905584537915567653703408231639131586631184065023492528740576986979700875869716340517487876823408980630579559080299618509528391356483582373201204634067629791799381763449261469817905230690879082882023419351885684257505776498159068057772287963667142362795175023813500927383236289752461739830436662842416451530393332813510210729778134479303395681535857773818262201103710917752339777676664895726054691220222129267622569308161284266417082421978465730546960465992698898421083523172467335483347723720283275647863321014441179175384612523585742894762464192837413367523444802590679748232718320050437737015636739428442723411808574502857225957922178833106038939718989545031238178599230495330025924374872562084039778299382033864312886292184066971827447176541362167882430741599198090810994661742458175325646160590369901114720246830421089264287303973004663520369962257631214008134997913397316881347649017130671278154314190901496007869170998017734454285204108657553858419786340049113159108116068300342500463114395401415768399453334760908407469197666398022344696919350746273697212304113453560706420966326779573067274867543875792522186223876874591855226134140654898239145036354514127878826161203934516350966864929756208835664596117621330110096095751117802222731364503336088241823445394636187049013734623739638910706680168807212017356347606698047732498216400272297549319014285392707170347096549601835258615816428363708493854563213040586060553572652972841988662635007516563048706276373223433742002167536242760173283205313507876732739653722218688976700202836509743550)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [15603482558542301227533048583526091660958273021919800126580198854806636631562564419589,6899479994676751839654288912725527122628123186361393484086068219797973797330745462612519067241611008081117236,46773449806566117454382389978762281857601324236936,24339485793635942417332294083854474,150209831821342174150523559267671155661560754571634119163439374369241542107294042952679575,305893801918962566251757721,3109777922941762106782305304773,20528215254728510756178784722501849,127827493566759901270794758731116232288906480951005997421064166118326068513321812268859611,51629113308450475797031986858184349201155321497504075790336344,28382569432401034986554902664743166333844742376699702979069147558925451609,645089414062955710541560068107667504531442632980362626901874753883,653316936849561740752334914020454257056356312308530526218617799004,640152900390992092415095160559995453016494425383461887311828926813,666480973308131389089574667480913061096218199233599165125406671198,651671432292240534710179944837896906590992493993603384027445641569,646734918620276916583715037290224855076044286396702644437399814498,1904721992009558250371954791461486745096458550620158333198292456605832134886408547,28382569432401034986554902664743188114575005826884854807578420468672250212,28382569432401034986554902664743079212253646679063785409184485361955520869,28382569432401034986554902664743188114574113341424247286906908786012111206,28382569432401034986554902664743188122551509824526637452773381366084452711,79549735387236393397238762797594857055518213053749536050037096,28382569432401034986554902664743002984350671586139269904084089636447732073,1715312115802756863169355559104210749272878698990380407407742525582956080275683837964829901162,51627593042942016812148547180192148944287891744301777031086444,28382569432401034986554902664743188114575736102576565936202092937701146989,18821509615428759932782659177144300888996112610428085122000176481915865229922354676079,2519868371812790641695514491551678450905843403516095819749873535686720786738594161,232510008790229278609857762629576018606856129549923966803944161005557697298802,28382569432401034986554902664743166333844174409787917148738211599211610483,232510008790229278609857771610139052160364291869923974656773748115972356489589,3464669120166141966132190400513098421264241785865252701695055672295799,232510008790229278609857762629576464757895646808754580344297723423572987134328,3464669120166141966132190266692283703364047421585472424215130856145273,28382569432401034986554902664743100992983585610683189847954762800306471290,28382569432401034986554903761003302256362844743519150414278886258381865340,85859938182070448887419641909335222912478296715075044669268573885176939710498332005951249955624370558,35421009621313155252608,28383391806224897762232603947020301046995293885481585306315391302485590402,2416734624242149630103517413764,304676167236186241733869957,1742394604503705669748898067961323786781062,5709551623295813058546935834961247533507166600,85080895838114635157125880259350741386,23193218745593327599520539116838565368620656187835291069911258345235297851116713066900,25962445012733952538744327611400597,85080896363045947382709650666074063256,51629113308450475797031970242672122802202026562124959789629849,3109777922941762106782305403290,353932878367456156263132987565876517224862,23041896886558697577210145881342367,3464669120166141966132190400513098419885037932816791358763467522490833,696982703249619783404944261748107158929874,28382569432401035060198498437966300907930130183111639373832022223466971627,2525699946428766116524554830316,10480908744398741187995348135625499966716785773525035621913932783429595977837674699283610223952371,85859938357287869469643543593147599867308241311024088491728380244039493621935743953308215538581684727,28383391781537306813681086164605884647929990239951025478887429037888553469,577623727212786262813206331622816133827150462489385852504581784062,25475964324123220362352663968072191]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 138085767476957304848635910632863087097637443710271271867957076391254121475192143197373772182227740425002525736645075310625989354033983842372848424094496697312874259585960372262229819171904558478171158669064296563994621034304853206681106810895474877439507052404034279163205663295377311103093505873026584584039179209306250703683346308763388066643769503085460996708536595378523533588452849265313367835880050979410279624492500810699223220438584770995496698538428553530358469944211324824490870866219710326075316412937920886531413930783273084356061026870903311203413904719998464335542792728816760908467973307677591546311337449847747853377760808084390756034489142593408953638163935203741380884659174085887960457704699645738848482633655425395833587841344911099368650426810866828723813968788193999146170164629873373732135493807781138792244795589068182759572828068661696960891249094060147437171265721879925547752017921534955428044152663374620858213483821761842534292190644443136983159680992453340956857796071243339846690351758284484050272394049735526270825855318485907850667277061358986088171239795421638349651055136440721709208726661272124357202051905777729514200041396121248814909837983685693448756014873003005511993215540275521527192357778345659888924439117416876913723084765591906906281464435030777789666986449611723414953771318931033985131082234956209391867319636688790331355455225114386408403488924029536056625779880581203135989696888641743011157138437105120803538295289093665880707900837358369175608168369832731415447695572197377429412785161674549743289341775561115157752474960158445103198309206326072452973037164868607515192949617856928987755302310188406125081100906499345454367281661484325266990069935267934546690428615243686679767553918692168691471066724984589587479570052346175370079701236208273445186292308010989500534481596841482399700657994078982932234339811729642734894660405055101786443710796297164996012600180643776127186563869989634323044907190873676332200352035582939172418343752237803848332373837665038119714514221902427721843608492341124135697889577393773832165622720529560479785226477456924951388741612186928625869172631233158188876908601999296280014475675560555568187709849577802577827959790818693981766033624442336056966344449197439504820990408654849651499465021080400847192618090953001653831490545072608218391451291330968788210218719369328046349428393999018494413421098118095271965374696567304285166929980347896809228271154351157946217226356722209117399281366089647635931454751531160628439379147843544170446136440092685961950543177476745683419688020097930702008456316710333907402560467444252034883194527165180801123539521689082004468320483721195389086964522270018120262003801496640998373801606684935741836953756986109453778547142964001349583437566466619903214279797252109521121517797343345500370371660498300546866132410107939653137955390126326487560742343957494155458184446040546008296874814658602484189629418928036322609397957875786338134744418276136907547791409029097)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [208713946784002256839533280177427563008,51628402290386274888506424709753786952992595078013436170256933,696970071039894946382862043457019874263590,5338492373338034460345794108112051459361506163508778546238750022615592,34805288373654612761776108930777641,3109834742898240070094595473963,51629088788521821942810236508957399395357822614411879457407532,10385792149422749001145461331378738,3464669120166141966132190400513098419966167571231398094502452593082944,232510008790229278609857771610139052084124424220147459750426174590021819745032,6302256283135621816371966971839305268836697171774340514569,25962752096822261307580941425492746,274490611761449387114373332245171979022,3464771155711448088054053104621057236472155265539642297251675438498762,1377629194755591236724185251129220162798540,232516856279762398609322780072449129828196433646758368319106166510972771943386,1904778086643746167895601162636776586606040999191467592279267099721573325947716571,28383405307592602724290667284758373917835378590507430681146514809042158556,232516856279762397203202963464800142131205424319070343490098407270859947295713,37340443892466804999139,1047162827299037938817744982126318183243562043491556406207536376296230736217324726468737942511,1904778086644069721814215167944191432381684461917357466721724536889775199785763839]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2904256464268776603855620718014624357178300264703861264891418116909972264140367404335717378536505814337491619095091026426039113842564449087638228993772658901347441030053329642024713286205039676793064934213939839627244076065011747444186984579568692188458752879138602836999188291805500346279947390867094778974032816509288027758860528322891055898282512677560822312047434471380563076633011873111166981090431723926875031655922571115486440883781053733088052435494372843227444579184967727805913046263843329180549785402765098856963909858290309090884413916278018007495243260627472004545045129036716252208118959661834865378613041986200514679139412119937260735496155997345845903723924319456071434798554010870340640816450358656576365194115645699971553986906347543427975375857397293471861255789593022040314443437723442075225836346312353844903684633323225764529823789630501674881778180662600803325016399332202784616331843364338654107863094339175432058045845737924536716485592231868797200695985419797231515006228245165904117496863745073214506350693538152815006992261434626932185072718256602419091180981756920660010664335693071619805436170647700049620269842843414223120120974658852435365510789738797118260797451735601879438304392839403108335236391784411575638724897259910229509976128752571370836443464810685247895748808108467052629739582646729544656559006328887766590250561851141036394039113025275130754086860064730604419491848631694174554110858941151367000705240489531256695632897894355911224854828583054618907011691448865260560055446491948917812623693611414706843900147274019073610527981259481841126947640100130510409155218777648780439501039489854886262779446433809523289519300743298319273666718146249957233728793811510807675507630766207018479384636555287038284443499133892554340055037150100962880016523976135715603701989190216570836026369088632488192249947692731824415086896633140627692384970767273170595967552523899577290913081369989158848622279540594539489978234939012808657776922226477330480889809877343500120654979766454527967748233337466902213656124702869173542630837721414086969281864411477004542725439270659176765864445497713530477385727329899539482918661156050919998125582259606683793074930747655103191210598411868374389917634675307121833616718288386629463970898799730116114027393525804269921084069335394430443322628824798279937985540443214312981707417277473325196893946208278986241023323308258559548733956420399937605177367097388153685173514074296732920528029665655870164365744429519408494990427701551597103605249837234236629845241220798706545290982535778322197700505183478050141677662588831504954166003621273882408071106202598874159470417322707131629849172890974662697259121658530543277279618095193354979153305160170329934284935934106675062514538203196748904408420961428345931187519913038294808579119034027937221775119975906391229569061258442377362960858085)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [422945697718682627936285779366703853305825201473854011559056950481,77103905656923706592079835640368350420,51629113308450475797031970242672122802207191758591575160964310,3723878398533602470351252276439,37488323858914101544152,603951800129925559487685838543733741946493153890229567990335980761,33059411797997385598170,291380788044465580995560668,1236231261293539838298515895901630240526744797655614687,960860968794200434062250414460559059095252611638248672,3464762926983752187973445873833922863828582180891852227594929749017987,3783299521305050683868794799500,28383337887973250633088953890884888032950078354342386598632120051569706492,19797771156020980372297468034074110,1372123522741583080756562539528367146485247]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 571651974449408020113527713745993436824020949291453239214553980331126886067813118671777088596899045725473185229089134941628096210683515966676007740092709668751114603375644412281783408366381082409751504857786960559592562265597774120186687880124479859866058090747158503979957647458632268181679933811624545043953151655700069379728965051728545164853960570502487615624709024697101282449440872736673764759096495795354082429739113332959162023543644003096856835837373212383669309637223063641613950711952593012116873353348912125386416888799046699473565502923078382222715052855039776217832144571123284845676182155069128246795226490187057059816224042949331682681944889665852239304525168510587393314147585959472370138308427006912347229784217313269914943353242274001742345425648216377587671158719437845374554717239860265628403201997829314864967172519879863906413385654596623868730202730484034476904230571227449238901171300815755954544300811733773482643525353222491090223010749489396532007851489771229549097027815001693332400683708598616657713492655871894201399656119239320056049560453978824720677033775792034573121614742672810073464042844626160632211892187186803857755384649593511121901292043067557467511047078152837218144522125511894532939254506298005943743390908098772466742354739284591126175617803247796880076563683573812868423957508002305317618987719884727210108662024311834362327007167914514695130061891054431017638067624020726727387773146180733558198776061893448977468330555104263680770465107052776011836929098388521030276991231885296983919322337354425776015142945039695414221783577810366411231130281637030657414670585233604860882048025470198374786428108491420564819948575943237459189231390021513518048733963607816218193723677933494496169129039096219514480196582118756547328530503992608965770887122402992165795815779394644110047800336982530452465670106562015794524611904006837077096274517026570293452669257397263098471896769124566354571594364657679934706783784959830368969587245819588101865945307264235198740508501114908298200968061930849198498660771149554267812825851282314408286444527028703142577518304107074632917583019242150003874342169567608083280685362467148923226770772705291931687678684384073812911537314883459073617655816339848853807411980009236484565996336413931032821721755416190281702536677316595058677854170321724689656576872944307166615246358133361728639247222316487909261152647968380399354233646691747602459956222885496618461865434454268510424876934059335194523733815103823974700336960162679989948818507273541486819454529976069058330320570380344033432776258848644996382692433304716646215383827784284182104828202083407739073948231353096021122543139070173577117547483238909067587196798690414638460360801192241040168295636124708368937857771060739998297827247307555285841963579622799645226037728117140)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [422944693088055071819243790851304155539635112864480857720829691710,3070215825937757376390993594176,422940875948185831959900148878701873109576936961194350181874583361,422940875948185831959900148878700737294639132467650609135802566466,422940875948185831959900148883354901261569873976492936993902085955,422945295420168309743220283689573786028009640376009618843872708420,34093528557769791260485,3464772798805647493479319423889200240918351387323972662207391223170886,31879811257309774595911,302267762221753456221341512,6302196416374757927991389835982722914745120246134236694345,276876482852898336198149962,379611415068972046080722763,33507808469383044645146487315416908,1198439605763145944131210889037,2505892905800091855576773019470,2337507670063300966395765475151,2505867515848834523959157999440,528258590493150081548557256148089704248402500760123437911934584660,1904766324853398635039659376549897887619018292536581243561717146824159811085453141,85080409585238432431830829305556911958,85080409377227022047748994941320087383,20528215268028023045654385540908889,33507134947786305012396238086391642,696982703249461311363880024030745419761499,164842852066229718428332432609404700508,85080409416816924345767013384495056733,85079273245348761317871070309357373278,43204697056424252662152345385433778015,189993079791097039604543065846339888804043578040659738779157153774945608144024301600687970,12282972588534180561099983389800478970255278084608929271102363450367699139348867020470900555401064,2387036148129485328607315806133,187015879487062365344297554429225951013910262048972372804906189792389963623577817967413179,3464721778320673394819239080857602587008119640939149722369141670594521,109625290238385477457649492281969434623558860064733,203099863923908703805343235264635881448289061836168062515616081867526401215244842347671451678719352067962839076074257960375863267,46773717306586240529583034647882011863333064165348,422933242207781003918756158604438012411012926252066682818257668079,5709589710994398601618888193412633170004658171,1802636564730466371827248973820,44580974299555656199651274853605510890282030352382,669752802087193458217119790792167734265855]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1075052282400205496288838470562179778014024693159081298084704537985093345800920926550637784782961291023565334709796390256711429522652393870141714500528121188294221368665139106839578126799106300739198129288818863848183495963780621898757155607717621479184953290870852224098993949317289009595265231331138789379802871830783484824153912772328464086750184469444211988273448062348527549920081295578703229512357068719199813167783058009504520069217850053619454644116571361987591128057253254507831916666859123251203111593194414224013795590850559225990471611076996507383577290493559231819094559400670594581136325842459118612552091591721763782881333118187671128563449752241377123215352828965128611310116579596590585239442630523626486114513485092958200996302281513259680137086258836060105346952096083392619614395553878725260935848901889084148938759287549971543837514604700555783298930727402709379043724583990509775796399484695947765817014034063519022128129313264739809404539457606523547651102667578049668645981547674578931331384849538771334831702913949181388996980303592635295781845857140701657016859649095513754404573781363530460957050394231832047890376169999182216975421338031978090100534791942706435349263280315790897309584357682234055747134671863274785913149750705008967104320621723504535540498067949392695999908978984526788892591394145995269827740334046896691042079077678110733070420464157001126279407684902247370565446591061546807532296193457850266277751371202098964882479124240688990060287981759375759907599666708769412997367142421655843542666795815229630994544452062071777419301072990656061423651077725797514489433323718875182947792976681554788391439611974250651153647097652813141586838349892731727836076396562869957955008778050108464868473133032046495408936744764869607084942993933347249491067734780041353660759693636087707554821499405769526103563141173678717961997200634802045014881993064611648960029924195216214702226599432752501265967826643339888385776499470398725929954746577882404605277356606828067028412171187964575969638098764320845870222529440096286298533508479003126238461831021752102321794862766920730323819099520011638835927842173012849436581012750188279591270949341939774983018781414020906064796115215702449030506861159198688921799962724707618498745412556020013554751266250654813693065625146274920084447197712303084668004526319627588099603863238699578843654222482890413106270106479282688872955470974383934060325984672308176777861766117153806175644058767444369444897959788533504453880900849984550555889848937709814671058004922733714461895477733324214140401108597120985867129177413849838270764843229376306419240769564096103054605641266077890865564763615633725412199575563822093350976710769213359818090718390913543188081229012865953084391836561722374077139215677102644480058636241874263724952598689813650294790408629735928573276214060665496291860569609281482523265185925676214479373457571215554800008002887532012274062253901664215607673594273819374114239988273645409821924506919864)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [5174360963117194438887455758878790776087791616,10385851581424967075930314766206979,2080014540567569833150925644613477519575055,422944691886548635860631447903837993891494938987000133651149015124,51627593042942017079909948691255273534343722163891563391797369,305892030635161947978451067,127827493114665063173019886128433519083594810476490247875190719806179447078378977916405896,232516745528296552034236820761255844717190127417126394452397882342063972731026,4103816290599479792122311665905450514641635475,305895129976414305964148884,492057490232083548621147934129833907568048197476439699610454116501,2416750341606096287780224256151,28383162628573458246510195084774973819893515321196264048880912389599316123,51628524896018778315417498642419474073099285050708208802252958,4314014406414307527473238300497946003385391803829261407653455255750822,51628500310234129441537646175512451192097958137644567871015082,1904771752827992678212002851368366383670507516447560509428722049081175350895888670,1306842482686674560739539740471879649380641,422944290372746862013676898169114532564518410884860046697261091138,15603927258970391805252826514982998439276661946593461541811625043129141153145773934924,28382569432401035060198498437832480101191492295056407027086436283003619730,232510008790229279213146171039913790535639912186628612334918549406028911266207,3464772800010679276422583281792432449580186368488095607502216402749916,3464772801015579512443490851106034628999404308844044174613425490414079]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 76622858977092409382455601049806807099491679662146631323298910627789947214684702710254417945839046135542448947784534817192095831811164752707328180676527068436006916087229562552002771248182799812313313025002324627704234825681511125263761631895950529026891436246810903549950736740084417196793444154957170631303157229100513268249589156471998998330693533546669319622712335681367091419621905931596049608631237556879253145375296245485385361807960373890218380607628201444346793758722112986379503367103760674701236225935749650859849925602345058012897699068026877800575193534259484099366609728176039795611060699698465038870024497976330573133655011141931571635648069206645208979726019321441353611282333063283823793159702126135056812322440933077121673476828968407084548742027092364153956147006044181168640282092020832515886269337999398741366172812889573744779294656581540477899406254091041332779571572079437728981895874205137580048886557285921619759689622621584691902425463184840078339494111695309798729033113983114902551229306617137794144458075938743626003411648002673268451555676551378553573359952726258236790736215176300519242256208266774007758417968822607286657173295775140928845858626522239760670495182078416423499522297296631365308095016866732252687975375480644907950677071194470276784354422027005174551448637239114512907419370581541900403642382109794878377887333760773731530073518029430566788466443305596022863264413511836158727666578830147375766453494371754391192809305956717261229966067384848406707982233117598168472436656437427876523238996676676157518540787100238685899534992762103197753689923089053544314521896800811130164738103580178330740547749613808315966703302220801636669374880947169439104957588391546146394959569272911613340584141251852166649156422640441567222039068812228363974785567294258559541203968185475608342323366282271193006141495259314420041063581153757964231352974406229402046297797118945388887493238058466709277554262031539103077614207370796210168098847445494576054695453844097631623737844548385032875099056293221826543897490778873703830684117608509363668661326093936860496765124996388103777399427618078066018467251175798231648316532298209933584864957308325145192900214170930772166457518159423790901465108096482627423836648331880496805904603734452332830004179795223438362246727642804273535792853214586169047356338094007125445189249314297300626085342260994318633244479788774163883070847110267722637434072457057228474256105593970531072579750086846403712775718118757677064073780069919463195089688337825167590804592826729618574861804153236643979875082617762719833932278808109651364865704149882565570118079222296670447444661318674030957699248654759667396989625570016695410065214958086549933071267988697861774585065019367666251410855278726179483185157998844324166584089132603776516582736807885890476422548030692895565700644902943647326793183974891500646382003805511187659449559820451782649)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [51628990873437328203002182403793563501388376747827897601804807,232510008790229279213146099203819937037766950909560784993073019339350721088040,422945697718571877534416561917963571532984431895566121953502612045,232516855942702173967578451284795781409605973925720009081025717347195991018066,1904721992009558255314092844668712361893566075112182352628107811907779765172226694,51628941668949898817496186270771487279478220919040703200152239,3464723423825230716024184975772525740802224381636829733199568916204213,23193396554290056351257028538035105217678249773309372537344925540648700480933084449508,51628941668949898817496186270771516993667121818631905714555686,51628941668949898817496186270771487279471137261203619396373459,422941679515299648691867821551388096885009182998105871008429689813,2592647119602165702918177600886636873344150173780170896665484798422208134150589015646341856043187065638090098115800386541,15603949495577194237725265641163199565741006469385176421707163319797746606828931697663]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 116150916879973770794753659217672564697983203587683788583294239072790987854833720504713901878992630864469655741117883334729732951813090623943679710862101787246224140808743773782630141880570338957435358745570465522285794880208963823604862747704686011214837921171955756240070972921590470415431403089876178517686407737011699295818797247079041110826299019669913882881159173460484081761608737363466446991686845841104652948789389890861257874948331346175065967323895093176006263169515643365393530319117646650235262945205253068279920817640075790754357626179104447493422643894661845740959236170478432039757552366190880848511359696512981838155620413849200402832766425334480272996085823368377491823255317677247537216015078982506157574799490944688173699547388487718053015129988785153328344217145607785497839035912014579564899549556806640130896888749141689237040722095799744886280046624479997879678236969402516153545054410065680472861591493861398325497031094618006907814660343065649647145441690003914345619789757172620732610058506347520877830259933389885041951649887050740983865104485177313972977449837738965651587996789978058669433099416279082365371642653731003938396636048493104606181615487175615627487711491390087835281446716037310190587258004712586696401584294103256736293633316753349930991461619648141854086220116012213887369560746017878710595213558084632010635355867802777043392112561003272243722035797602536408229485970894360753555122151620095994379041723220864112546846530206240937137827150020292231288505948692714098592281464147043679605118566117336946761586903251340031107156037976696194269179530152704070110982131944034049106790564490672498962617850983887306586580156608575922785145703747802223329373700867391687876342699933620197160125992626451534995763391810071757743298355147617264403276260700772649292585518395383940287516023078959135595694398471413733904975973801583399448339823963888693862174441577047843072740047900230740322190056399812380910379168942595599156714791056344573682124507279401800663565755169159609426349954011612347170578095886418899955458411777848481283226396151697344924989118557197415340408682638464080249054840592262877571447158856386060449381979060055067962414222613013828615038244502476383662294580782980821114344946989277603974839192333671773670269526997624959729489235129387361242662575777899330806624080859890512740244897305158224382258282276524561627914973502176358657627693192779136807034452100968925719044773601930744251918660828012851313639128631140076391632779387793704888707780811317524913556513132687899240680530917256138958113536820457797325652101060221398910111952696840044906988101933846059670838537100711470276345376404159631172777148440322664937179909911082500341580200445207542655104788329475846683168598203872558085579138340200407229300007945274369568560524696972)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [6302361043572985695495139925631285068294816560203908959307,24339961197672090489566136931372108,1904721992009558255314092844677692924213386861183911774627340513395881898299673708,1904721992009558255314092844677692924213386861186426823132381631294372786190863474,381747823172715679489864930097019579834696708809898430561805831490634087737871441242344519745983271693648606473538680,301056327482821820817919097,51628622987707476646956521185472001527331543430053083877395578,696982698705854903084097495619037190507796,28382569432401034986554902664743188116569983833577695607513662265884331285,28382569432401035060198498437966300907930130193015160130909001775959690518,5274010871145538655045694163569944,43204940484966876809023267388385053979,25962752096824622490820177493937437,51629088896279068458773996072920294889956379444467206814879075,28382569432401035060198498437966300908595393228014934625666548846602145197,51627593042942016946105481487430963868502305672155736304274868,422945496459108246601040451897680544828812375654320042076957232565,373638795499210437831425954815532543983724364946477340458957638836846498434489,232516193388532856612307339277480520046280681613118163272450367765285270638011,3464738240799217874802790322348880124506931822369856759546720321195452,51629088788521821942810252460017897093074776871375306226421211,232514647397397255680352775375892213925024302902768206717404793612326629461468,3109815400085126236027799719389,28382569432401034986554902664743100988331287625435984292791438089325563359,422944692818410696837807037846753085693621609720679530227884281313,422945898438773693980095381398828805348869684146429328625125740002,28383068253949979086653052324326467066071986519558307243180634508683562470,1904766324632515852884987799859583939657335748107998769230516125737504425324236271,232515751838598752456042126562489468973804670692078357844882257858157043699187,1047162329793683728365216413559982660353689417771855037055480723912320345136943065013559414271]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 283244219701062617066185738534459250598952146706495993199058854492004019168733155628988875432064826396144007187981506687419620201652431015299381252998579978044325509774523214972997759848383506071796027874068262823120576819369309724083019360544840637797655139581641938033261389718819862603977048579878068640972630277935845816187058084855396025670995185059558710214009570427976930592292386594845867312435808885604266671654000912408652573393052339117837407974013265545094162875539238813953906654621433095773075616384767263164449990415067174475736726803667185015426289176545815472981039986095516733064703534016079917215901241358759645895952444371663941116608133111529897825853494219821774512609915516330683913704488776067686245687976364671456777029936002291801882492407014967086743028701220560723688932394012867590853445164509711031404421997106256259404281896040219241734174991720541860587082131746334127567070352199449120461995493477978407225596972176720020507120990513673240613109089585759809603246134991706423852295918860457323279271758476154564114937812399383244853636186244069229937814665897201576486755998264700131852684886746374809629723307214708719839817262963861711054964201168365878458029065318987803534795718165533071995950553513921206895160950364085442908638351399308762503635311639552685866899600469488587214815767366634912529509659871741928193124197029336184111827448483237571715480031489258653377853187563126576076001286127341257971646206668690986307662275294364770410744658757211410479189815830761049140208332791241951582350026506074992067833711774595689341735780538065460972585947243069026880582177162830912719146214585428334182845123524915605397016034079440149218407554695485827957339415400656183661474369524472426811220672445337236626932738349155738551686706497218040343351647489726139459981846111015160746795902472387965673984027359721483837509942996587511403338937957102304168385622578047240705726215941171586655181783313691622112341656250750877988084410453108966496817379427570133323854249574591097597918349502294215033753275749700321214175448823970627065102337858343046754673189791003030679692562658307930926381016043435393947003906744350451884677105363462051615584991170940397429540666671517347051891671276277788512453123947755679610310916129951164508568943480787115575014165950353300651538922841812013391748816365191986757712067881588680805217935268316616257968506542990088385979509737783697274397911374376779279425561818405548401831130863499240098147954709245477708945132699581183888269322138787946961766934666305628218227402317510093833772675811030474663042920607718282461455528914523719755676541221699064197097650809989849605212456400590839801648248881398319839718613772459475079677864193967186627284233648452741567048769784448510222284416454533187343812119363677599687069630451489599616416640898797325837696847222745419381490790036089679046059180785058532310601867361630785191382937635668)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2525689059306906763283541839416,28383068253949979086674004777263980433055145477301696942182533449449918009,28383391802932281439784813505092830009555306522923263248587505886257139258,1904765420227135306334256291158619049156870977367883073550440334624837342910664251,232510008790229278609857768616983698906685750510956585334619502496835211021884,422943086052041858115627138954542033084908592349829367887704280638,646734918939065921003843055762337189006169476909417742569246215746,6302340091485512919668908443942352555502246994081024495568,51629113308450475797031970242672122802209700515785599659986897,232510008790229278609857768616983698906685750510916966417659091869521740222418,51629088887299602399012928543476855277749307459132233387790291,51628107991375667773973572885304684581944529804359931010142166,3070196483124643542324197969879,3464772801015040074013106058227892490845847400004326720592135697780709,422933242207781003918622337801688194275732644003349087560840171494,422933242207781002457120564341221128884390242640517289900761862139,51629138010965259998559692952053827134925716737933939007475708,422941478966878017702019603574073304177274079323008659126238498813,51629088788521821942810236508957399398984600073255766981529598,51629138010965259998559692952053827134925716737933939007475711]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 132772856953406791419744514399395607243903879571807059637420029715630621724428605532562318825455282924321324890262623150012161140851889547827684736548274871556907936265446857270521418571283260601344327463710043374478137328084929635998610498803293640790075089439244378526182756313035181871625562271203407546751163518607205619993229854025335501793844106517560342945511004828820692800409894184684611813607835518497412988536606347919711838754488096909006703495836376536216120967617628398273334443169992905848468785129290043650191988846849711075765318410014331558626586901572835073034432358003152394260285744476403863562820207900431984973953611686054712089655740859469835014336786841106330090184478621375658148039563357624116440199497724472509729830690035368978829084298636701747185728533541995400810786130371395932875764400767612030617974419003466548223976761727817980449370648234525606810435243176266696087991382182856507016283199220262179260005072982648545650807507322915301547996549155256973367629882327325390677833755054054188855404121241271638506956521023495703779079089140358086418365522658742941693907686652691358217035270499496230358424848837730629443078159701365528372616558072034231274438010296209579289141870113091872344066989154985898389973682268333820854300674651697784255416202735089952254103135356254273617859555266369638325277755335565555537933443412141655047280814291903460489427924666798064363692807496727392938502235795480475264999889895034948548040241890952747940713095400170684808094792876737888682319020588932687458797127876716097614815891346827482616787945856283037770765540352508876038794187567455339140006692655372758683357385969074006183472758250258436438094178132428634615687789395993464054357582643921133356515159607033738114639444634222349859776021024809214027326544179389613446317320104592126797338451674606207145648187622094767781508354997112263119650662513719925774618827000071214471377920878251569550647428370281803529927739298546037870854085505607579557269324468843894726128532238359256700528512616621012604694831540543340107170766836753959756457650522352146844272466771170343141739650661510466479787649341697675712920954886715584374649718089412173894231735817402774267395138586543023132079777041801825621366321630557972571142689707747611266736163993969650159784893976443544500747767158740549631920093204128841523125821475125552119735699292088615079802650679271576331752216341763091692621672636132054945476766366089036922187751424138864891013578138987791462109372562858752041986129078018647417952511005222145832427551675450774545206459504116220051657650957195126149480352745615583686786448765605067257976284383423587507071601108865120641851784887818357823703055571972441262432891646489090452086684991029174103598165148147791197263974666379963793569104802713716793695508257849204439348489665287434009678134276387318371915022829238786694599284961125917325598730235092065118389863879931764687656)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [51629137927156910107456396010581724087643183258784143263059968,25679903520584933625858,51629138010965259998559692952053827134925716737933939007475716,51629088887299602399012928543476855277749307459132233387790341,6302384988815811725008551774803584291875810603002693079286,85080409535702689889463579377669165312,422945294488315232981717014736117473241107197831698997504696570164,6302304173621273875398790670183903718359868498806731362613,25317308723808541513669609928085445239027115785786828575183030274868900839316232524095,13203641914912256642042047860971860448208245058,28383391822670903303520875127552778333286935205560679948955207081023951174,15603934672380410079412621713468445026227350433722493603443124669849075442953585873224,6302381995660458471317379180013686865503177070571894526320,3723878398533908750322634609009,696978714916119901589026041108168096797052,25962128096456232308585561372676478,308313424445622903939518847,14006555826428095419675884380261888324557984128,41524370791789984580917285728899706423916064388256738832625757348112028036,33507808469375222360948313726898567,6302304173621273875398790670183903720868625692831230382475,85080896392779481014770135040313840012,232514095136358228678008927206691915260522586853309086690137597166929530769809,1904777180361791654268941126699718595843072436112066963757873556095031067118850458,6302196416374757927991389835982722921681168075443066032631,258615013422906984157558584261499102586938975952799735279538086204207095952645560766863936261204569973705349033336634461670789631]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 41668395785453630633152098281157810488238641546367984199670215610783733217626535317082073113609331027628942967770799287543251178665026728493607655377487858924650614542011445589508700625152018093507916386914763994664792146542206431949332913095338158083141970877746813646888470685017928666560258678384861175698855475928140143310337758667829024409396260775956900642702791274839812695574167311680367874633159970736672086994402974412423446327106101793114418806013180560755644615741232999164089821281897357208438985427368133772477499207875270531731363000055306861453944800306705961952225130342617512673481358536991993034604314260895518938800528711005462881547778945358938906929277334685567967788148810948199343161112732340241120938445916289099536260438846465119953569070845952195197927237385464827098862951689451915120361645718717557444729680599808858994265349272005251309905763846501692134536814281704889609012316038117939739120534387710822777740231943291035949731514814821354919291658860719439872655026923256124669278135009191071862175696158638713631812101231774808948444381691686013125091644089698628396762589936745623682496130958713355895208135116049562370598700316084682669348064444661971516783795387856927225159846708504392451492469037335030857229930939376945559379113061580170728055880213925926723269506120070654580640582583248643267349099194743280767783736967462133896607656713867385004117677673809990289676164156433779927511324000086760533055664003573474624746927031997179976432222471931591299452316787345772735407210397876504611899523145146827203706540674437045343605430870339691805570217019953357143052613516656795183299270979442670891980938890135566191783696120529929008281242689556157786066215932927661730898779711938435861975373186782364075532032838563118715244736472733187084702405534278831679747876007958434370972494188863705415591361711927991809231050224077920243845952296186352331481804844093572236418155643376506242037319386985907445719145684268626305549417869533343153087904395186709853463379488120463003569027755292181382287732736690663788862749704428499218916906949352392790985558246643664847314461421953066998902108661553494383854467339835507631828989334849427496922448996220282922895527854495003786865484270848336888272841952673793408969034458544732632519098990241975055664429851641776912574484453228057817250241494146362198893332130011139231732760123645214457007489493204055586303880862335852325543807508589608984321185885390446761797739448224967403045016873233649695391969202037526044253692376356346835522356347422414559835082743056716522133928409757415422468432750014560688559967929508493388259624745031979900051073015850246458812254186648004446837439667109970994368434914264631885381458041843589077582548336588866357435592669739249735394301049688876610996729760975924488296361073166317049799316167058208533929769950032442052231242254772005676849198013032086499279336199615497092310946372000763334016441298976050246603718466)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [6302196416374757911639226707288413955506316923986305274499,769311085983246815385647791417035635520166918248911655,28382569432401034986554902664743253464074684113149065043474598831571522368,45610204528712211649334998928193276446250874842937928104110307709259731903,51629064268593168088588502775404964995246587993070829497668571,769311085983246828015585420867061714034299765659718630,422945495355570765355501457481379015886385364114592450295611970537,154185806769592401369355543979166112963468791280790345265671608234489582273933259372581867,925102352301999394544544907456125549965401894556001937566560895650780761416222151638699082100781955863551]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 23242419809884390706783195401706503223888844010827611155857141132009778472678191242700213290664411579352950797990824668098617745148690240894702611623514655253928541996301348888423420479924713020510152225378550857531034676087483521209992019037923936827801967623723792400514062786081351476257207564450054843694417368369527892231094144801618406584408985087487839298305844375818095741070620499206555623560549533847708941849125901648495717356549879941752949500227470647748659511785190459376720612831777763713373938075383344392376563031331004239464834941967335562407967980806935245748279707356927961952245554354508455464985844898009505674555811213112546029300429389869957354114023814928758627561203981920692289510836485480809354377028995969324515260946395017680221166393595412845721826302560857917928415578568709917985670064742241700286141724275950058924880740096859865084283991347932258669788851673458341859435635546690732915409647315464034765721381444551858389396372627357839035549798461114945648450535799262438205445796375454067525262193335331680117447993695911184506533608207751472585932402754221550809869235214674946557764651299185515142227521290301846168244596909393665912100803046110816931920168068913785658393915590552995872383671729593227400187382059108790373813429303587744129561485851209893879339545653236534499101182156716998176345453595512819026727802334731536610466161783265648461626076971703370872210455801186381925668191864871566687037548033365229325815410802320910305451006960404337183242969311158716929323397238259643743528185778643698240557756396549296720479907742230421005232049367370889912762064810043312408280142590867778481320197334076377768046355811258093620032847072753786367550451173303026046759300686268810510071697981878972862299828574073849713397345792999852415526520154676429365610257629593362456312251740409773698291873997694981752238074282599207172831106014090218516243952957293947616112837264227062943063340330060920048037081315854007424625732078989791391207062386115626874771269116155826117886766017578694061227001382028788738346225005867292985196787409081007501922375719238722081145421185761431692392535805068257804278712582608158179128226401721557562424183773081095302622456736506534914937787118302232905689738066307205338314170256984931333257620943612419320908107447942374831848854784919102823526965640261191486989074044610840751980010090172063437873131492255870733561040671367230150147892121364135819777091300382859159844229958767324469289629614628672790063197292505472528956180474901006525437498233094736978719665333352019195326556718709661380647858000999728328938189924380307311767970950394926096226358578675950118938299400126886953006968018200251943415578593569050156246777261297109668818210620592582348272302782473790085493489908351618457216219902428631921442466459508988773581841325565308624651323722633053464564418093)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [93910044675689308518755833913212357851582875751476]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 53 s34 21504 (Replay.Compact.unpack 53 21504 15286984173292185155212660193708574935361775558308881138991956186341080943422196138513910465565620125002669194931543057273938802996626919218659397089334650668580639548726363344903582390800035861544447468660964856659486504680043119673727937665427982726619897543332095006515037808906700)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178474632390853428266726099035656223298739884493601377116669367988256768 := by
  have h := step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))) 21556
  rw [show get s35 21556 = 231584178474632390853428266726099035656223298739884493601377116669367988256768 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = false := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178474632390853428266726099035656223298739884493601377116669367988256768 : Nat).testBit i → i=29 ∨ i=41 ∨ i=59 ∨ i=65 ∨ i=121 ∨ i=124 ∨ i=128 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178474632390853428266726099035656223298739884493601377116669367988256768 : Nat) < 2^k := lt_of_lt_of_le (show (231584178474632390853428266726099035656223298739884493601377116669367988256768 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178474632390853428266726099035656223298739884493601377116669367988256768 : Nat).testBit i.val → i.val=29 ∨ i.val=41 ∨ i.val=59 ∨ i.val=65 ∨ i.val=121 ∨ i.val=124 ∨ i.val=128 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
