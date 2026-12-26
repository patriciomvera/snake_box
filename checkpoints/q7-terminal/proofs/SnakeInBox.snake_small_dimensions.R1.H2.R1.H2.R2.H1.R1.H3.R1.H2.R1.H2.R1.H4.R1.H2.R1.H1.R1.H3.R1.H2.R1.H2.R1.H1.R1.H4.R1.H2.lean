import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 20341569134595) (leaf 20342374440963)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110511187435657) (leaf 7379454313395251101828))))) (.fork (.fork (.fork (leaf 7379454317793297612932) (.fork (leaf 41232558546947) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 81000834017453136196747268)))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112711552868493))) (.fork (.fork (leaf 95118293049477) (leaf 112711552966797)) (.fork (leaf 25840603766799) (leaf 96217938927759))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136)) (.fork (leaf 114908697059469) (leaf 97316511015049)))) (.fork (.fork (leaf 114908697059465) (.fork (leaf 114909770817679) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))))) (.fork (.fork (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 116008477155459)))) (.fork (.fork (leaf 116008611373187) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29138736029715)) (.fork (leaf 29139004465171) (leaf 46732801122323))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 29139004465157) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 86321931657363) (.fork (leaf 117108257235091) (leaf 117108525670547))) (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 117108257235077) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 1237015) (.fork (leaf 47830836387863) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 1253401))) (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48930482233365) (leaf 48929945329673))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 101715631349911) (leaf 101715094462601)) (.fork (leaf 119309428007063) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 87421711769747)) (.fork (leaf 120407194837147) (leaf 120407060603027))))) (.fork (.fork (.fork (leaf 120407194820755) (.fork (leaf 8043618172539877081226) (leaf 1286173))) (.fork (.fork (leaf 103914654638235) (leaf 86322065875085)) (.fork (leaf 103914386186389) (leaf 103914654638229)))) (.fork (.fork (leaf 103914386137229) (.fork (leaf 8117288054694580748428) (leaf 1302559))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 7010483411371519295630))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 35736342749213)) (.fork (leaf 18144022437905) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 53330676293663) (leaf 35736342732825))) (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))))) (.fork (.fork (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 88521223381137)))) (.fork (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (leaf 21442960056323))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 8338730055520019054755))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894308389) (leaf 55528088969221)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 125905692565667) (leaf 125905692565637))) (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 57727649128485)) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (.fork (leaf 1400875) (leaf 96218878664867)) (.fork (leaf 129204361732267) (leaf 129204227498147))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8633913991695749628042) (.fork (leaf 97318390292645) (leaf 130304007577771))) (.fork (.fork (leaf 130304812884139) (leaf 103915728511141)) (.fork (leaf 103915460010125) (leaf 8707655931444491223180)))) (.fork (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524477583)) (.fork (leaf 131403519221927) (leaf 105015105904807))))) (.fork (.fork (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 131403384971407))) (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)))) (.fork (.fork (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)) (.fork (leaf 1450033) (leaf 35737416622121))) (.fork (.fork (leaf 26941189333009) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 35737416572945))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 97318524526737))) (.fork (.fork (leaf 132503030849709) (leaf 132503030849681)) (.fork (leaf 132503030833297) (leaf 1466419)))) (.fork (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 133602945179827))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 1482805) (leaf 93089501971846011145191444))))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 1499191)) (.fork (leaf 105015777091763) (leaf 101717107957927)))) (.fork (.fork (leaf 101717107957911) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 66524816023607) (leaf 66524279136297))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 31339638497305)))) (.fork (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 66524816023593))) (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 136901614297241) (leaf 9150449853405299277976))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (.fork (leaf 68723839311901) (leaf 139100905906333)) (.fork (leaf 9298023808194401697964) (leaf 1564735)))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 69823216607263))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356260913) (.fork (leaf 35738356228145) (leaf 35738356162593))) (.fork (.fork (leaf 70922862583857) (leaf 96716463925156082222497824)) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)))) (.fork (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (leaf 198) (.fork (leaf 5302198343) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 57730333745223)))) (.fork (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 114912455614601))))) (.fork (.fork (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 6107521035) (leaf 817072465783336024931681452042)))) (.fork (.fork (.fork (leaf 14698520779) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132727140427))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 44535388921869) (.fork (leaf 59928551710789) (leaf 59929625469003))) (.fork (.fork (leaf 114912724082885) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397)))) (.fork (.fork (leaf 130306960629963) (.fork (leaf 8707854109071898083468) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 63228026200147))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659)))) (.fork (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51133264076869))) (.fork (.fork (leaf 51133264076821) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 119311307530437) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 122610110881991) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 118211661586583))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377))) (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843141784) (leaf 1794139)))) (.fork (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 120410684874907))))) (.fork (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))) (.fork (.fork (leaf 123709890977949) (leaf 121510733455517)) (.fork (leaf 123709890928797) (leaf 123709890863261))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510330736797) (.fork (leaf 1826911) (leaf 53332690034719))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)))) (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118)))) (.fork (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051153) (leaf 53332690051105)) (.fork (leaf 53332555800657) (leaf 106390194929471084095537184))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 123710025179345))) (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))) (.fork (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 1876069))))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425541)) (.fork (leaf 130307766132933) (leaf 134705812644037)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029942616135))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 65428391780423) (.fork (leaf 61029808136231) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 127008828350631) (leaf 131407143297191)))) (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (.fork (leaf 62129454243881) (leaf 66527500754985)) (.fork (leaf 66528037642341) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (.fork (leaf 62129453998121) (leaf 66527500509225)) (.fork (leaf 132506789404901) (leaf 136904835916005)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 67627415068747))) (.fork (.fork (leaf 130307900137643) (leaf 131407411765419)) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 68727060930667) (.fork (leaf 68726792478821) (leaf 68727060930661))) (.fork (.fork (leaf 68727060930637) (leaf 68726792429645)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))))) (.fork (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900350637) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (leaf 1957999))) (.fork (.fork (leaf 69826572574823) (leaf 69826572574767)) (.fork (leaf 69826438324271) (leaf 69826438291503))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129722695761))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192074449) (leaf 9445818464107210014928))) (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269)))) (.fork (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661))))) (.fork (.fork (.fork (leaf 136905641320629) (.fork (leaf 134706483732693) (leaf 2023543))) (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 66528440377399)))) (.fork (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136905775325369) (leaf 136905641238745)) (.fork (leaf 136904835801273) (leaf 9445854497302812360920))))) (.fork (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 140204713140467) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 9372081034554964132026)) (.fork (leaf 2072701) (leaf 68727732019293))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 2089087) (leaf 115457138711704186634747998)))) (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))) (.fork (.fork (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889590897)) (.fork (leaf 70926889590881) (leaf 70926889590849))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 3162371)))) (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3457297) (leaf 3178773)) (.fork (leaf 3195157) (leaf 3277077))) (.fork (.fork (leaf 3326229) (leaf 3277079)) (.fork (leaf 3326231) (leaf 3424537))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3359007))) (.fork (.fork (leaf 3326247) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321)))) (.fork (.fork (leaf 3359023) (.fork (leaf 3375413) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193))) (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (leaf 3547567) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3162443) (leaf 3195211))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3539285)))) (.fork (.fork (leaf 3539287) (.fork (leaf 3178841) (leaf 3211609))) (.fork (.fork (leaf 3227993) (leaf 3178845)) (.fork (leaf 3195229) (leaf 3244381))))) (.fork (.fork (.fork (leaf 3277149) (.fork (leaf 3342685) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3318163)) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3178861) (leaf 3342701))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3309935))) (.fork (.fork (leaf 3342703) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 67))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 195) (.fork (leaf 90119) (leaf 10201653272))) (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11678048302) (leaf 12482723847)))) (.fork (.fork (leaf 12483354682) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16912539772) (leaf 17046757502)) (.fork (leaf 9664815120) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11678081070))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 15033524320) (leaf 15301959780)))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 17046790270) (leaf 86871082516496))) (.fork (.fork (leaf 95667175669776) (leaf 102264245534736)) (.fork (leaf 116557896908816) (leaf 123154966773776))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125353990062096) (.fork (leaf 131951059927056) (leaf 138548129792016))) (.fork (.fork (leaf 139647641436176) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 102264782405656)))) (.fork (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 94568603549726))) (.fork (.fork (leaf 95668115193886) (leaf 102265185058846)) (.fork (leaf 116558836432926) (leaf 125354929586206))))) (.fork (.fork (.fork (leaf 131951999451166) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 116559775957036) (leaf 123156845821996)))) (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 102266258800686) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 138550143057966))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139649654702126) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (leaf 131953878499386)))) (.fork (.fork (leaf 136351925076026) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 16107044943) (leaf 17046683727)) (.fork (leaf 125358553464916) (leaf 131955623329876))))) (.fork (.fork (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 39] (by decide)),⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 0 [17, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 6] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 24, 30] (by decide)),(m.upC 26 1 [27, 24, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 1 [27, 24, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 31 0 [30, 29, 23] (by decide)),⟨(m.upC 31 0 [30, 27, 23] (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [30, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 38] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.upC 36 0 [44, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 0 [36, 33, 53] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.upC 49 1 [51, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 0 [54, 58, 34] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.sepC 58 (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 1 (by decide)),(m.bitC 9 3 (by decide))⟩⟩,⟨⟨(m.bitC 9 5 (by decide)),(m.bitC 10 3 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩,⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 42 5 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 43 1 (by decide))⟩⟩,⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 1 (by decide)),(m.bitC 45 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 45 5 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 53 0 (by decide)),(m.bitC 53 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 59 0 (by decide)),⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,5100638211,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,81366276542477,81369497767950,327691245096975,362875617185808,433244361363473,362878838411283,433247582588948,433251877556245,50583172648984,59379265671193,59379802542106,332092513292315,464033908625436,464034445496349,464035519238174,85771840229407,367281180872736,376077273894945,376077810765858,21208797219,19596021796,23354118181,27649085478,57720213544,62015180841,62015639594,57718050859,62013018156,230921334984750,459649822396463,477242008440880,442056560644146,477244156055603,512428528144436,459649820430389,512430675628086,512426378563639,28725579832,24427991097,398961164933269543421546555,58794086460,55033827389,63089512510,63086891071,34536232497912903700545,204530908565570,178141553659971,239714206650436,239718501879877,459650896138310,486039175204935,521223547293768,450852653797449,521227842523210,25503961164,29798928462,21206896720,32174977212080062009425,208931102888018,490440443531347,477245765029972,490439906529365,472846644777046,490439904563287,543216462696536,208932176760921,204533591281754,490441517404251,486042933760092,490440980271197,490440978436190,481642737930335,244119770468448,261713567125601,525629111111779,543221297156196,512434432610405,508035312357478,525628572143719,244120844341352,270509660278889,521231599505514,525629646016619,31947657324,33021399149,33021464687,31947067504,31946543217,31945494642,33020809331,33020285044,33019236469,26576785526,22281818231,66311590008,67385331833,65774129274,65773604987,65772556412,67385397373,66311000190,66310475903,66309427328,67384742017,67384217730,67383169155,60941766788,60940718213,56645750918,302267762492004626020765831,274910391472264,266113224183945,266113223659658,266113222611083,274909317206156,274909316681869,274909315633294,257312834621583,257308539654288,556419732115601,547622564827282,547622564302995,547622563254420,538822176313493,279308438048918,266113761120407,266113760596120,266113759547545,279307900653722,279307900129435,560817778692252,547623101763741,547623101239454,547623100190879,560817241297056,560817240772769,560817239724194,543220758712483,543216463745188,279309511921829,274910928015526,274910927491239,560818852565160,560818315169961,560818314645674,30507002302834934255472677865918637,3723878398533908715133967536303,35421856170492501987505,295012731564574974149791923,27451673835331179581622,3367337155829698736959615799479,33588581533914097254983533853282491,251482546378130106297258173,311907879299243541086212287,23909610725211147210944,2416152770,4026765508,6174249157,10469216454,36780085448,38390698186,40538181836,44833149134,3490025680,37853958354,38390829268,41612054742,45907022040,116561923903705,116561923379418,402469848453339,402469311058140,402469310533853,31289353326164871090398,33650536567599693697247,394124871286943072905269472,33945864629959086248161,200133935993058,186939257491683,472847183614180,481643276636389,468448598135014,481643813507303,472846644646120,481642737668329,508035851194602,516831944216811,503637265715436,516832481087725,2357267556681259372349974155502,101210296560,2476167837747515523381427867889,2525699946428766109927489310962,111947714803,110876397814,295010370093067964573847799,3733767402735228284338795843834,473913975381508598435877115,494455678061052546466844925,2060145022143449308805405741318,117296390357397353511685126152612004619517305622791,113021456648,2416724952245188803111183749385,116243075338,301056917940763964056211724,291385511383846930658562320,20771653705709708026163038458679571,295010370147117758516138261,85080409585223917500413821525277937942,278084965896596592349352216,291386101679666085457367322,3060342529211794655077981491483,102286266653,113023684894,2436495720376259463441191375135,309521760167592166357209376,308311653576219430940381474,28042366043830084112676,229723062631056051436032293,102284431654,3773395991840173693419877044519,696981374102783336584288512231770890441000,110337495337,478750269027835068952154410,484784271504135513069195564,267197991683150166724317486,102285480240,696981373615926277934134157719443315626292,2535609512110016986025940717880,308304126367774272855937337,2198811231504886504404969623866,162185370026511246986551563982979010875,113022505276,2535609513438380717716632736061,37783417958417406103871,3783299521305122794240196153664,308303240906006947791933765,170161387127468202615645079795671437641,24501764877506079494713451443851594,470287788290532664729211212,20771653705709708188292620749050192,470277161668759962972721489,67797605706495997883648211980384342357,309522645683378482124132694,301055294375075096216506713,1992894264339822927009259099388007521128799,309522645683402684265075040,20771653687573164220604610439745890,24015571433298488652639064568369507,24015492190628864552925920927945060,3723877189608053071708579172710,309521760077484981921517928,170161387157184808187556202357419348334,461828407236833154376339825,3763492480381354750471275680116,10304702164991478401066422056653173,111948763510,301056475002715806500065656,309522645611327497235796346,309522645665370692764242299,10304702166201142054406405964435839,37783526058004213338497,102286004611,111950074244,4129922732009881355041239863685,102284038535,82956292488,295012731672674566863458698,3723878399419406515654096589195,2535609513438380746302056534412,308303240906033340366393742,1881880445346907620353327534479,297430878405763610013012371,3050428136091370625695795515796,2466237713242430244858865783189,2535592586705838537843216519574,2535609513438380695724521132440,2466273982050450724810612576666,308303240906033336071000476,114094805405,2535609513438380711117683921311,309521760131528172617109921,696981374102783336584288512231770889916835,3763492480381408740881655828900,302266581756288516842918309,37488324078818037895594,309522645611314291016176043,37193104116044647141808,3733781915305984538622387294641,4120019211105230444888229417395,301058836456188620449812917,84416119848346442007584596206913098170,696981374102753626023345663105172505924028,24989077542822864908519858592584125,70456386216624323759461067773664432577,309521760131547963826409923,372358007887384040822149573,43204940494870398008804077117526118855,2198811232685478125122112393672,115170382281,461828554846790351815905739,3050356800613450062417428124108,30506011840789780536677421177147854,4129908215306549972306515071439,479948568225676996370371025,3733781910583041524623105069523,101210690004,479958604479581744309408214,70457359891139638563532955323616924121,110873776602,631607277945756658586032111525664624611804,115168023005,3733781910583005487027845075422,30830520495764186410572067213316576,116242682337,3773381483992360453135567294946,1938453072505124126963317885607733932200419,696982703574227489305465605738508566008294,3733752895034952956850417570279,10304662541229516724192954207572461,308312981777792938081489390,30506011848043778176258150432543215,30506011848043778176258149627236848,3783299521304960605267365433842,114097164787,253228318989209752806616308309103350266,2436488466673677722497690833403,696978715322273227601225813210044405649916,3723878398533908723922275439102,30506011840789780536651033703387647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4741160148456227389994558154176729684166677404012146704087088716918848293436230626734358037602236937215880349801507778227600936808931473614813110660036193897539360915589386026092757749330129714542991946766888664725619129676679531654240853563384806306019431276261050723144051109054256849789495512119395220251998477102139803461989669624639508580110178412591309735349966845955214719936884273311014042882900076250825016006255215574718557915628520137565515144288353604402606230037117720849825470524343571438241109391950784930015480563764997386278124082224909945929256398245068684192050035584639017759662273674771694620197985592587505927289458245409761171662822194449964359585061522564538430326382762951443245061009205517929146752663585090215747300618960713528852325751992877499864387259053154370211541751798969458985269909752154659519454966565410670104901108664882664391448921168431351722559465616971537415880608109024451822524462954572951036512147947140476770199481093326927578264043390623234698875652981083436110112283047594344031404534483230403786792341169802245911076480208117547405605386062635329468890594752163376965740889206367739806865045123608475183523143611727360354581068169984108982033124605340179517438066551364969874722893622837434779629899710487620258134055346613545429879736277982694391797902234942252162535015143639157048705981589205215858990334937282339619662235473060543430594897976296672688818373426175631408237372267524486879061211486016417106756661428749201348500753694940710614333710445205283903714875635950268948324098066381131484294674632048092551806075563388539084408042268352240781334462544835770370339907198507146865563411786598249582658914682788666542737509970829589689101475350929699444691311143953540206511758343579311238363036803644432722518748570224474888965127224033076159763153778967633861892876841670284324456280831505122957193743702391328963694014418375359220920370764766068427176993675692752095506644560692970272236930426063634780549066419357385756643638886493958382474352424185721916479264061124978873074428541143644707509704436725728952731484106749391821956257698426187332402486721438844611057463654128506721012286912933814898990684809496855370574485695034406485732664094525577955525443098308857114567454156501055227114482382399053980691599111794115661041277832207747666601591518531879420693155384669731435560956761482974157464679901155825265151747648361306391826072471080454643770501359618980789891547700938033733858865726119166386388083080738667751656279142249514861735330217419459404036408686235416699493611123670103157256757301428880921868070797185968382168833714214771772961968167022875936571540795601479093969924838079798808202591019718306617994659247163585976285372685164654594167287827505626393898342209634271161162103250166053883818375661506370805005826814858739143437105521220407875694728437963589094885311814315884502911667629537558050038799514560861058071873843548457199763597173397569427691789104966998663960650167428885282926485747180500741879235388144364190775695509823466792490921818081343824261913299400409144642770456566020311719163169313438655360729891342321775983233156271689964964582172175395798128201888034920386444847115200457780321993593682459069522394562570098846769504581403959485619379573483170312230076858871494232973537289365588377047975736866487936901951348322040223074742321895842792056740915951968628945179437760404080269055642708724683887662523552426223086375367244494912248386581153170647652302864828364499924834455485568670964920253840032066610740602971390601751035554493787529983682607333596793502990768513875128983465921255879143548527097584201291796196704623844732203226537596477037673027905328492512857916347634850949540477437023483244710486492213348204903027743672423855334241886160409521062905725251751946207429215270698103356298822772304804996993106353931702030569044869048287340866618836873002104627163054770347139777680928291629216503689777960104234744559120194208535039906799733908351883584247976592439763509470003496264442730943071840821427130303186898182123499997525239584663715291317452698794442916253821471277842417903103980918311278344086745977060932895345111621206440405641435321934821114311955669630098294311071911461883278134865450435304200245444768176493204362604587170790114873130876930)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723878398533908688737902825984,1350400623226967356942505512586711093481985,3763492480676610742045980365314,2436495720376259463445486866947,3773381488715303467134850044422,2416744296976998106867177787914,25962128096456822802567500238164491,25962752021863695313052498836361741,696982703330828645146361929322973008728594,2292419178002394448254877134422637060821529,162184964378319173067609205144074097181,113021063710,3763492480381408776077034000927,295010370093037178250170912,114094019105,309522350517430315079471650,113020539427,110873252388,2931607651213767676365062214181,253900693057180352499061286,109799772711,461828554846790343225610792,1822468994867658184605565194793,4169536812676645655884194386475,3723878399419406482655862362668,3179184781248341435964895007277,372366714822651027402134063,116241764912,163514598081719703039442609691827180083,34831632655246777520693,3050424501049698372594478256695,111949287992,696981374102783355927101626065837685215802,696981372074324490308988527741520248083011,489630011036498777707057733,3723878399124258614864468775496,32470161148251430589002,9220223581589710578770566136371729792775702976441353769552,454574999821002989960434259,3783299521304906568672933286484,696981374102783361978372380764608531010135,307094608108371947339879002,35420667275173707649629,23909718829193849737823,696982703574168056086794538922665426522721,272041074722333990310548066,32321614270791040504420,5709671416650001142840272022768066078205547109,3773395996563116707419159269991,37486702611429177889385,470287197922664710911758955,459410703171527897864082029,295012731564574974148907631,25962752021863695313052498836492912,30506011840789780536690616122511985,3773396000105323967916474634866,2466254643221887598878313484915,2515763782460643935792207303285,2515764992124405370963802002038,2377097571032919202356698878583,2515783127635229241674271887992,2377133843235266650885569974905,278084522940507657128972922,2377115705658155273134339330683,2218658173032152669816417489532,2387030109256474011974443537021,2466258271770738349567987487358,2515764992124405432543969350271,170161387157173928150219493876086674048,2218641246004390527169610977921,2278072040624558996555669770882,170161387008599358343713916928835523203,1393962083348219515827364133398170193171076,170161387157173929478132861205995131525,2466254643222374060205836931719,3763492480381408751883483222665,32174472690159508329099,34535655966782998516364,33945143970446965805709,29517817271173190390414,29517817253581004345999,442483380261475680100225680,336094070185619924984599185,324003336069812544786797202,355439244482743809409618579,423138205676134613663027861,297422908529495076428681878,19554540751508868847479372302324386,1257898213499540007081870234275,1257898213499503969488221246116,3763491271455336935668464652965,3723878398533908715125376586406,3783298311641415378067088446119,30911660032861337989466484223644328,35049271596843900279592537636475561,696981374102595161235098419262847787504298,493257378863210619048628907,4278463442890525758129441542828,113023029933,105504215726,475112864947218479671546545,475123491568991181428036275,109799248567,109799183032,282920816586834132208521913,282920816586834130061038266,282920816586834126302941883,282920816586834134356005564,282920816586834128450425533,282920816586834128987296446,282920816586834136503489215,2317687329479345252833615614656,2317699420803901020953556882113,2515777080644479552719444316866,2317687329479345186862916965059,34536232493510022730436,2317694585100622562435784315589,2377127796244516961926984307398,2317687329479345248435569038023,2317687329479345204455103271624,30255578934535570723529,34682797512225863111370,27451890034504525222605,27451601773342047933136,27451890003718199644883,20284796639806441709963896967467735,454574852247070182097588953,1198451700629332496592531133149,295012731564541987458781918,19797969280834683930549271726265055,278084522940507665987343073,285340734711818994744169186,302264220284781501363098339,3819512132756706021,2416735833167861145145346495206,2525695107773648276458404778731,37487134910811498943212,26043881732822558899625518589285102,308312981777792936201655023,252573927969500865359264574892102456048,85080734133505068915752721102109676275,167502525477800362327216208234809529078,155537688445777277236388497035341140728,2178967920740494672309856375545,295011698492852656843920123,460619628919076135833965308,696981374102832883205835612903788915725055,302267467019816075650634497,2416735833167915194939288752898,2416735833905766943472515977989,308313128739176798293398279,2436525944407211570107343934216,2060145019929785945975989375753,11151717557364347468132089246422650823326372619,2466254644403037738517286163213,270826835087190140470203151,696981374102783355927101626065837685740304,19797929666752836502499743209001747,297428516934256593191146261,3763492480381300689674970960662,277154422952952319775224271699651990297,2535592586705838537851002163994,1682441102791253266012954938738618488099625,10170294133399294109311005329875657360950989624,85080734133502651064185549435918652241,2387033735443474937917381448532,85080409565402373451361176314947867491,696978715322273223973710376501422668944230,102285611879,1743228743095269751715900167016,84416120135610192093977317069605344107,277153449228916991009379161167478526829,16770857370669050256152377948602193532389823344,16771527104855373096679928679402300760640492414,730407740523206884756173353980178480680405109604225929,2416730997464582686614689026954,2228558059927122110506181628812,5709682307679990462751960078178052320597382030,2387020434898185801986774012815,17039762110298981498460749315861600842341094288,4159633292952730481638818845585,2436545287220307378776486646674,2387020430027524740010880668563,279289906678997778231399317,297423793973217209137468310,36306615475246240863128,339717010757789053105083290,275660470546840765208892315,170161305997832209107589792235242361759,3060328028448395935792596390818,33650626648388334130083,2047343430893508856518516177117276456227748,2292346735076584550212145894468149568476069,26043881727984345999176293940335529,19148892559436573398894741836927914,317309547632615659758158690172641915485339541842367407,3050424501049698372588841571249,593522905270037535316515603550956085777330,957903259762409489183205083450839801716730023319573430,317311739751245410837715791247498266083292263993185223,357857391305911442713318345,2832520458062155433599218324427,26043881727981984815934859117728721,93546855044315596080299903592860641317021302985686,42960324988981436912474616236541192888683271637341314003948057160067453916,9546088455112808392950174746615341507189578209959973304494862993468023210495822570692982530511870,2317700628991976997636257158143]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 67289811437140024707700390483050359685592972888909082793287418039939891572475856443140897520478036999549743638189470725291030246356362850646924267226199429909804286952767750473144686655424638440531034524889337292928556839619752205241699767530732110052250046774569229277575756629098186715001360062439769802322890667217434071338797277545949745492240515599930665464111721838094811686626138402116327724850282849171963157879927178840611231964469532867726945763043112844269606824315186172127807965893289015480397317511003345325689910485161915368657785248050492272977924300032088558736635728315089522444328150889658177565177283534599150407989195087977618491743868796983772598730638257977393538965063949948193610976353347374007372990303716800564553922130140636608830100624049943781118582647698246728543595428281383254005007408360670591979977954088402885905284129256948545720678979323000277011938733274288807508140072228614600553200570565684248320752184906945909731126544604276780702406247186582705542125871986611663297869720983174601522579622611742741847816505977564072324902958310650156040917538977759687626168733264109117459358731229729246344557276698030791154993231398591204338855871344715158975796007197255350097939944552275863254626751762102387679905182822998667530553439412298567668729191473862138494952714535612972958957408095372379494663397701287135036267713758039487545871821320410064645449911485102072141768320446764815731699600987481606949897935148177356529670246944911236452133620433287044710979844526660219977558645426119613480073152904062072807591352034196159158466272239411778224584677732047026508966474814457947381196050668842514841149742145715329683421961838753396059031984080115211833555705940601524269993689837437235020628815303826379935451103759232885311144917962547791925836708742985124213652466356807651471380323904321927596370827032344276738830633736073596983303894434258987262441289515819154774478080386005236087361004329131089935364284173234083877872232316868127728642513109594242074422792654086747180908271678466596401727730627625944504236952756652006596263424260194017730076333032527826759514134793820289676356524474261909355105270677148336772224660576163221266487119463963091523236885960484076150411126652065868958206532197009755719978172725399166319543070855198025471068086975225218973825761493114737612900913266033059208471935520921199945776489935408052816689032363819962722488033752105490002694523314152571612301461812095330162124600820323981087413310563826418838069753783355836256052964986002926485535561808395229044844254978991212770095114011659244712103106056521546518175035954483902636922381157504908922940174170236419750145719385602197702279752841108245522026117350970572877477385299258125459898325589899868587837178567728304744902018028893920872723603310560673133153863122241769357556481544272026642246510582123008469974048021219616822255625368335437477591570652926229037621921433183856198850126522466825859117909578138315128427452357376099878136022177644461329943619931230413371830712044354641273723333667070366333822316913209485830839270801376254836389686720279761337824463527226506654010829232430660045265641044779794099337595536469806829920170759892783384785271723654233405686501624649869821817886623594747996182569251253933406627575259501828243703171149570272023012123623382847117284730569049616657632702968632472849245767771045400769350755149315408876907155552902536339379585078663012103713930847286261425032672348204692041390820115882579451786905672721176809996843628549131522904576283928907836479767261095699387568759978057121907547680500503436483938405340890642035381226395393324586650170433919884687167335350053650984)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [170160494651867588470210661073063253007,231610463506356724405590283520895418237833735696405739993065095120304523416685,573444380758782505737837053573973776647226089132393283394482182760914527974273664750570411128339393647751,1043080797142336011880166403736942471620579351948467355699624724306918870510637320571446072497,3451264850889157736294802966111764898470693796333074082522244056061123,308313129279648350223537368,11419293828651806548417128128439496366362531041,4040787420632753455921579234531,2287986436843855914930518725860,2228552013379490587304383485157,2416730997464618722024078578918,9612937585880030404177053209725538007038655396531092526317,295010370147122172668810478,7847143503973658284911748377297404048158097499451397477619,83086567542033778560863185592665511220,51427853868765515730166609023679931450834853610839509065241956,10304662541231287863867394925827432,309522645611320897482626410,15543218847946264664191970914913459066879908591508813696138804844978167584609121834355,64484666840084582454423471032291251503201754246265789121271179,6277814192599209686524225169309008694231399761939507680663,5068680622315439938235106248939357037134379435150433123075338419705291,421296978892930098016878163811823316206920098894875341438309078521,1393966070788669390434534026821494370014717,84571269638002457635489768449968694426842270819552203027650047]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 101027114520550024921306076448006095203570235659492087541805262826996332700506826691477849973089824030439794068899196219636806802955543838983354508684534474979589231799068333712081342899595251215382241770402561407689559852659959759655541577496645185244873530491498667457821559766319355395989130460174170571151048800952475396702276933383141461574643211103167510749853026551919730214710455712485074526889707091253128444217139617337967664339872082890974930472718688186921762100800792284369341674308169118379662226479990077846407623637046688679431233122456666086008876133631185931913716740082878681099300270733810898472074461012229584448553643617709506246041922479080732186883927699412356970668738299136338702830248137298247391338827370179469157602627078287354136416395012824795824305351429005378340931424527377305281775985532076764921280397652006936566008252314330671428831842254417032701159335842015181236473867338095277900379703795529602075363090210960424094611743984353406544011556085179879612649433943477546865987888207487748077135440246674652409267112391538100717865808699234122537631388445566977809621323576766468616075703776532255751076657137344021067851020661540596169426416907208359846187948676403374816284752639002425506401416983820803819208501508692350750809070201778201030672906329859050632468099187671971401674546413598628138296750759481564669039050510559656375257718845411786104686836469255622064522588751447534402565043044478749997109485702402379180462883852201938529772232657469382326012432200350838529682521634592831521898773083919419442411935223087814259610174149766872602583088495827658914277134173798308322889345899122525038388619110200641611880117322368008339193509704672775492045254119468082208454106736684549412959247739845916119247835283904763554992941978408199214691477524138104900428096959744767006034674951806882189187908646259341497250012101979789379114780364924999823836584173693556771825387043159599745409855602290470629006744808784767249676786286797344954694063065974904063992650009462792094157288985904533676823799656398925704470108591467093719858920443190729697942916806198265876425716567611937651645627843255087502106402423358694494314614753890318177878188619599564642691634951428939455297253699542657686536065526692820504614779880582265135297911249868521366746146829772665178266959716778387020544746388812399870447351865121493349405430009778964251233037312269346175731674473595505841221076247710092968697404383175345843279907957621644300225243457524432016176506519341540799060551776791875370534258757730402354851279711186947195299020898298154529291595894959484571613447790962545665937875377807372582850421480871879541379786311497162224052605594100158614239689536606879700001712267264699263292009097641706378240608204496163987787785021818427595409211548909092519322979559049643320575878822949102453656281)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4107742508908418611,18662045389796671472433365094569524,295011108088942715088803383,2535609513438380746313332135480,85080896432399607344587011642351162938,2218658173031648205083621791291,45677323562231731524274072920384882694458347558460,291381968834106118040458814,2535609509748491449034037270079,309522645611320900167079488,37045314008291889780290,295012731672674566862411331,263883642161099218228120454721857394268,2047343430893508838378135556919698744547021,231612009524452278032061928873014264970705686299697874905236575422075301238508,2069121502376488532262019579972065099388653,11240773501612218706010086268476411836876625647,2337507670653596706381431478001,2416744296976998197031157798642,11419370051901996838603929705023149524895209206,295010370201160965587343095,1328615238961551985240533201467905381570296,85080409585200949090504828480282990337,2297893588806168727225953851138,309522645467177110828193540,2535592586705838493862751409937,1043089252123155631794130040315243836788597849392373680004153202179106524508582388714821326693,1388516896887678726222996641882120607733606,299849025210844260129281895,20365995605281247586097345128961899,275662537807290264305571703,1043089252608822856656942252373612870640560723397978684843190163214157218422651671147078162330,5709682307679990442941291343284903423822796710,1350403942564537833399225782042702287706023,1747775317402372344328459111946112991106990,5709682307680071592390374684877676746204813232,92813650544707562719366593131980490862063630194612,6277844125980377767710723209691908691568726495426115508154,421300192793583441979129018608319350326454268614312793767918475213,127330170219196042665399853402722844258190044674373174358408844914593155868752708367226842,6228780282137381445522970502033270752124913022263361017839,421300192867149232524807670208160629485200721973439322044835371007]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3395190831444695210453747654807597100756573540227362087168371271305337319691161783665943385610914520481035628304801330104947934740933737598638587373323445213986505059951689686181078794131648454915350386489663758874651089057683873404775505442932341086502805124732774653977087133718170393063730664294754448503774683642331216953435721207150190065668095477777182847103232919846085847581286743200777587355305840618891779692268944146147315975592583236462241043027661374303104585426664795795838661009951568363986388842349029114837090024241987590049164353769834472805623561310469740777718433363437469389250721940571501406510676555973856076568204122653892327055630544775428915769978914166892240852111555872687235836875555448450583313601634181959656004326168529911010074132552084588112830288497722585279171501552217025428174544378103798888437118877663400033754451896294234907783629741832516936595686615596860494623524186506851753301237938011690431829606862375990933179745629116370209419868093396449026746684491634617004233719283204100855948805819873218010669316385310539900802943438434690273061137719110993648905322968770422234727526041953196067318921462884889652697131277186662369431498855173706804997709669005778464088729717865378214316666392382523405580383809734094802515204350986511577451860178929594421291734284856011515199404746184002261138214798574379334316224218567383130563439761771936979937768013620878927635911557611851160322873549956586169944289994742027576488233711530801071550060416602386087536484863800700632643923206683441996848393999457859003650606419854705116186949814772450681342136108353344921334728093103075950933179048535157948644173173926257988078732087805574890127018798325054823787636786784676670018703816253371610778073215680433414084724355261171595888707288424035240859200153963978260111707465254919500921781397435179115620786769704423812568826095073550754537674943576964002855019227501096101291849352960696240172083343854251126308622169728066146731183544649357384940150462232881644079708732195180172564557316490744961439815539743219985685440880400349372569792778326591288223616473554391648571541479139388574445492462459449447907649506649539155281725385985001510573186035275441816265080870739457977164196189673440774165974648970155929134554179277320791352973015448439842329925971614470810942355720613424254509778507744719028573664464915198896453540320796196771668902386904466477371318604502473249826109839145356426702625113767890580563384159610286489402498529702010074662877187385170814809349011074756821692210975752876412595243501845160710271231952443129254873904169565954787869804072404767052797440438341531927374210729218156626591360451917476358026370842638291808169858028257653160255452317150733927564555740925170044514426197353065518301410780124999486644166350725507868749838065128331066004693618581485018032124854092395833115838864877572881474903522693674224300203936421322186304889728389482032)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [85080734133499023252970383310096472110,20122596786517113258000764537804851,680639844067660772995213827211660831627316,144902403829043057225597377790586198069,27452052210267646138423,1350403944430539332438731522341208832809075,24096770406033785638477357816879225,36455018197933184129147,20771683409009863266485343301343370,1285060426603059688528044073344819240179883,230932283598560457939294380,696978714185903634628921937929201616296109,20122378881261805460403184486062291,682521274089744608352207861758344638988058292668111096,298634195586411921426684154,224885882604043194320361723,34831632655242214119677,25962752096817538851017280992876958,1897365582024906190339561330028121128529795575201952306891766686038302876511803850,277154422952952319775224271699652516300,35126023839124121131472,28189921929233952086485,297428959638095568348846552,696982703574217583366856150860193460918745,691536856150918650112532729344155108448752,29518339723916216670705,28272761645321150343020061586226127155695054512231244261769829959334828538,1393954772269654791471970102519562608908799]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3256631116086472705695731666591861446065383355544181971081541134670515801619231288041361669766494547522280702791755793518606056236888727848946264847421780803535807701845473231558595859971821142161471915364241852910093886172242097190456810853764434831702540363355186070982323253325909739147827484878720598379725713059231448722610572546716359884821647252025573432050232154164925655659171726096942537005320431400732726601457847837981749124280562520519908443069775462121457467705760097952604339513484451326054322389959914976252174797480562524104966852540128832446766195654881997984440281769140422036579796604716672652603375044362336426470924888760379292494978558736532867259856694919359819954583024480251242667450580800099617863212797892095694811878476151531271517567450632130062424650850588345475604064685556522406793650637539586329664866643590523976047783410701315498761971808388370716551476111745064059470236125134590365832990979412648636545663966347247532941293192559480621097592002002712259796749601363700198603325125259613210418032481064809019374220307148267469879345668327018643677765636440686792533181901799461496069936895945154222565395479091150189158478553059047414924878930321809795032837715672944150235954609027928883629277092506792649141244264629709915175212339947937595948757021667208225823937208157869656679537585161714002280265110351518716333649347331147018929236157004696649679322080388402468067593054325943213452770659855819383165270536722820527529298201670614020406533480276947343155661078862109741266269244071770127147517580320359070573139307285298956323173260187432300906803560416014999341110338886215856090775719354985120524158443626966907192748699229604375484214772125412355469505834528942222999562914811789436351486232614359687907950458788138187543961303026074395248577350979695013715230287341611411746501159942513591086940034180914024391484110225636473987814179779285649429323107522829341155005867099738632300586214696046808310972962515214607954674602841617257205720692293766465070440674715551574195984143342438077321067599794835406192840469366452787342842715966234947424840682281137141023182716500655032882330954399844817321176585478731678796954159464851942428342976948589106789579010844365372746352758409177467862304242046248867729169904812540678733571692390465231574254019155969694238474302841141531226697315779025664477837523606746760063218628306915422700776483733823360511677693748246883778440408656823776501979190330321115166526154836588108240889703802402584881919786154509831036140965958286438025334173149324649188841363246569701534579481353417054982890957817933957431285267190926578997900174238980689526322215266862119970527554290257230350532500989534352439563099991368144581946962796810664613341102153823706500239966807439239083506890934926566957108805452607240479745186328210866707474861951589255588570785668251856568986930341826840318218193232638189950995861)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535592586705766480249178593903,309518217906306051203832434,309522645467163914541177500,309522645683378491520424610,28272950381402866044279451201165518076328382182635967713499952759612676771,224881454845033547400518308,2337443590648406740186889231013,286549217611358090137770663,2535609509748473419229479869096,1285060426603059688532028966447478678035113,85080734133492979066594167933251492538,58492928428080466500660679877782149820,2416720116099134423836301367997,259947093583189105867266754,276876482852898333780482755,309518217906306064357268165,309522645467199112336874184,170161387038328053173857262964035099339,34093618750726335109842,454574999820996384031808212,170161387157184804055089144904447498967,4050661917871631396599383661273,3050424501049698372587767831258,18243686561005654557808087485114705637470837471,24989077562165678022353925388409572,3423140386208717544,167502849996346760407578681674709637870,3763488853161210035830299433712,2278081712621411723947773074161,2466267943767591076960090790643,455773889440793453876878069,261155133526676654541413111,222466703393909317098969849,2416716488878863553430177356539,32617663014660034665212,3723877189608053051911195859710,309520579431856254428027648,2227012519653604516969650643044061765901057,374183153098463745821511475211967241250153042697919237,37634781048553328581383,2337507670653596803153755773704,3050435381382074904257051630345,36749337333015270103818,3783433712218764044866279119627,291376655703572692219435790,409054566226705,2515764992124333313368958769938,1842250647316016467262979250964,44214974365898902536844484252674918008472383724310,2535609513438380704522493205271,2387032521352044518912463149848,2416735833167915194939288623897,2535609513438380717724418382618,3050387024349290319090063022876,36306507388855183973153,297428369414349415783275299,309521760131563365848554276,2436557382677474330519436204837,155537363828188415076355337539832060711,2466271568626570575564973415208,302264220284781517201021737,2228552017807249618943145876267,35049241881443712377145271124761388,2228552016921805903403476589358,2337443590648406740186889231151,1252388663510266938415523193126412930063154,295010370201167567222086459,74445774203715786664649797383481400127,33797732162838648167240,291385954159734693022899021,272040779520321841877621583,3723878398533872664338930375505,2476171464524974367268951989074,745385576194940383405553730415203624406406491570772820,297422908529501671079779157,247858867972308196580268887,1383067730532398134616224906285248560307033,3723878398533602450560311925594,10705468509878220485527991427042395426891045727,3723878398533818590357076351845,3644784427818549221708359277416,45677323562220431382320058271890768614548440292218,27585225980556892053241351174396795,3882326258719940343936451812221,30698553024673011178367,462827223952971180708198270184322293865344,290177470233234135163149185,3060255484043646857000322866050,37488324131594596031366,307104349412525485645634440,3549205980934085514,281713661888837758700297100,37783417916627104865165,2525689065948707451321907485583,1842250645987760821963344124816,19960278086147424687370381167500177,291384330359841057743477650,276876482798848542256012179,309522645521233511772429204,308311652477198167364377495,20771653702080126121739595567405980,243019918301084286475344802,454574999820965605759785891,2446459694656197445091262077860,155537931874327154052499199695538428837,165508034338067274143630648008098257830,10304702129925102784113584255572903,10142403270453049909069244167625640,1312287004208619690570959212860249768139689,10304702164991478743359784409111466,10385792185696870026159227760057259,33832327020622881016240913838644140,10142403264408420234480365308222381,1393956766192807864975043818368048710884270,10385831800987052239343518724791215,15091123008167146522075523541244848,10304702164991035931339861804751793,10385792185695836269885367168310195,84415876746671973370733302711711669172,84416120135610186781315010644698667957,83086648750910034172654521025814076342,84416120135610193864954839932163857335,80427868191265308566993721445680716728,85080734143412215417198796830121139129,169496691514600756586147933799960255418,84416120006802767036113277992681085883,83085512698250258351621328679371316156,1241490983080968519200789682732888321465277,5575801602602520441315007444661238847437478846,528232676876073894516816813238076153816590332690841940058263657407,691534197289090749127813928426111381806018,696981374102595161235098419262841076456392,5709671416650406791040807536877792238129650634,10884048715314325628377512897066519470498716622,1677068371670753600593998911891938563759061,2416735833167915199338140572630,2535602256193645803446979042263,696978714916070380360382073191302124805081,1225142812666903336395916560183219063692272,3033306683286135217851984427131962270359534007875327675282662334667775]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 50670487005432294609937431572714967366105828355345981674506232871608841717099700825797478160783845712289646288382111928367197222458109262549881698618016611803107314143774913976680816013724119978901260251176053036892054479246958980751493503806453773019823064606330699503272832982868359781742032991182873888777040379487397895796506479750852226687606144096247240726453907407290385184883546157743799517797624917728053576525943344943764453333407203189987702648230450254894404100796624739922172420195636383082364057540634772015420848258705179056231549355385642023930379268297501191559054551031675478141071816350343095368070770769464338881334709942481719919150458922964891301031638230709783632327735052226250602198042593851810502174783498983695031137981064230159472599787634474873986335385718695351532592709422450623886568526448205683452293938151977472895576653997806496334502150970105196269899387281729687746254072935948432265753474832350771343882439558661906163948129414255695068093945404074279045819394492121553486609576522410744343665613322833284879042194812359527783068491987642430311316527177735455517800488129699067859072733945587349486048052908607017138047353100886393927156262607455696864188696882635747290619853745685231315572573837107752527351756337651360458669715291580746887241097125583168987452203207811020801568061306394167707627867369904842165891117905804771417350559147005948508211947653642980866738767342214488961939322871647610698247498430505734653343474583201738098649081547162474660611243339929415951713541556394855772562242561935973228510598829388441895789676984063779548506563589420152152068590819233229803345943074927328939538435904075239194923301018630051662558599624518560667971996443867793788834742434306184856143952301344059426856975901841555064073712287316479030709497043345765074144064075136171048542304444924147100473000385897736619792346018874163412836339108297446615569397171407573554104615710375107466866218292350881075222214179246995093780988187036441822136604161851896248224315875411105036949086675336078733124157367518124597630945058000323557447271652839809366601266552529343856185736757823575519711004296311481907656616798430719358071040222001236064536295040409323920435384922656961211475097934002050672993660169717799219038189514570440354209890214441865459775637430533862414473952077403790100767252593180098209851529568875426682227818147129503391651886882974779036070226154845313346401139067380612267484835091753168951918599234047885201757089396001693311305640155265756304856458506225965943993479529931894386288987275372395370174540845691277089998194454099990467774166764052100429648320181329946605871621128520798663233300069983595656941196003582930679930309846513529186318414082483819126436928932596331584174029074006826185633090918764840603005548696250504562866419891819234469524627986138354283020983320272451616784777368393685596195997871003948352000188598699044666933022696956355413695122316525890624328352892844618776428524442349257707804102961345743867169610830640734044701466461064679136153729019439170253522008484652013542622908069350285899694621819568560221900757498614915347083470691171548497425947485461964583539470651127761399917067153744269225528248176337403438113583500331477999945053271250499375407877496456319088118569351741381936485235870190018684261799825601587841736037219723365162738833460354301259944129142548081707125685716340393501468587673893164110188931365989173516351957061380079281958606906053395463916717278519984)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [281713808976379604833344599,37488324114002409987164,272040189134397693611646047,2268180609716298327384800435296,1225140153967443603814727965023175359339617,766338759660112508049888928413310000372612460137225315,29517817299764519410788,10304702164991035156725125017771109,170161711725256064053231139056433044582,224885882910287967639084136,1328615239042711351141044206864313817570413,1842265156787323341012868406384,2535609513438380704520614157425,299849025319003227543575666,308308849382854663074552947,309522645611292308568743028,2436525943521749829174854392949,165508034357877941549655576294008364150,85080409416844729344488270072202435705,17201464286141474253042658635291773,631635859755516942799583328910709858901118,25962752096817538851017276697386111,2386996251363792715008245800064,25680461966938727554178,275666374063410497268653189,35420883269812655266951,291385954105731089848114315,2139381647728746745968543931533,2535609513290770771524779252879,2535592584787088904016773520528,170161387157173929478655283160816622738,225993748123297664182642430146966756499,3050356800613450073410128485524,3050356800613450073411470662805,3050424501049698372592063323287,85080734143383198392956350007671037080,3842681952546502449131768650905,309521760167611957567560863,11419337390112333567652650903207804246779829409,3723878398533368230394339826850,4278471909355921905637561998500,302264220266753909519621285,13783254489453086831756966835369917469020560567,24015492190628864643013307981307068,291384329783294536016403649,164844150140446770134434710692234763460,2693850619857224027070871641294,1393962083753917244847881826510093286186191,309521759915375181712628945,3050406367162404153156858846418,256319723558434733344595155,165503977400522946018635737128819825876,1851340786573254927083765854024025227697365,301050571432061099081243862,301049538324314381729176791,29856974723800339592247008747101401,3723878398533872686337485446363,89162127075855619674888670595607611212051802561761,165508034338052766886221319868325371107,24015403058946036005546125238115557,2466271568626570575566047321318,3050356800613450073412544404711,2436534410725430145571917634792,295010370147117773816503530,2535592586705838537842411216107,307088411101245885639859437,11419337386788614432134643748259989104413711602,26043881727983903277318524911262964,169496773129572119229503485552516472053,3723878398533530359980925164790,2198811232685460106325556403447,1012748121562419363268428543039043153304827,3892308352275585684643925597436,3852694271018453515847153622269,4040861164074389980213006900479,3922018920302993473822690974976,3852694278103012178428340018433,3892308359360144347225111993602,4050764677304114359831013498115,3931922433532717853440697572612,4561024039164517858134198911539033344412410679037368933637,33102734679070388049969614834965768,18243686607529851354858780431838919354449337609,67965401937489588216912665776184914914785712348426,1012750780342929491594304355894836433394955,33183864288462657484598990573083916,18243686607529851760905531464284864537988111630,67965223471625010464847424371001997835311239077136,4561080912769983706220264211445280006282731109865821969681,1012750781316604006905566364672278699121938,388084079742191779422969109,2773165830933891100104580144406,302264220284781502168407319,8296568741402431440926244781330535959532608793,56377825827973983313178,2109703727635435256167126375708,8296536068313599910259693291662879780931575069,696978715322273227601225777172449145658654,25962752096824622490822376517246240,297429254335577019732663585,2466273990020326920764349259042,213351479115639299944514897552012352809,309522645683327902709423402,32210308575502828848766356556029228,2535592584787124941610959248685,27156904261108635737391,365111831775401148487540017,1285058431381535308082380014119055580273970,309522645611279106643565875,1012786674935244311597114647679235954384182,156867484299491730610544173940651924791,2198811229291259196762193763640,308310915688428876219194687,1306843150870336930568281578274925792009536,8296557859014696159317139563468283978646232385,165508034338052762901328217208887516490,93547211899800236180552425447189339572778282327373,1012736156238391615325003055817730686065999,85080734054256347578266549797810117974,2535609513438434760912161185111,7552694794671081210812156661409537278904421013193765297496,33102734679071863861594887078878553,295010370093037180666092891,146230414751509617428159044025984851294,85080733895756500629881883407323929958,297428959638095574791593327,2337507670653596706383847398768,308312833789489389597859185,11374735893067915120513386489968585729474633074,11419370059213399812909366603889111180806790519,37635645818847963880824,1881890116753464543982989548932,1043087760396324483554428979584862457601909438793136321091046100847016099024291872831863823753,2179031993956508213438052474259,270820635972375050818723232,1881890116605854540605524745633,3763492480381408787072150281634,766340952269380441540895444536672515025126507969060259,696967412583883564673603673563082477542820,228514431779182815911681445,419653482787380096293318925698377021200622769449880652210424815030,70000534776891845123279165867739624365601396073037203623019773783468203773969091599012419499520171493,306089561735805762505967158450226034026670088882702229324882386417,4679292698941205107870599353329572031144520154377703684861017543852633050145387984245176848868998943907552767]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 340985838552803012918707403773757762382481022334624044962071893147838401239211954533756084341293691777001811299450727744646750254133204333658556784391639769209882845304114737932284436914114840974556340663617215099470746788948497756618398591714631953452859506459012161072831425195317974048520491837323591075493502200567228084957192649425410260633624912169262994288912876281903812545970983664295523935996783087032044640229006669842874671065067139094999427450366339395156145010163003342372155678927106233790178520857013564109793553065325363848384622670441015363865778038405023674680337490408014295767820636548206687821739752471438433074711003340329612931817693423547387344178069170109932031519215875955460088736418987110737518601562023834949086259141050627273138949865555548109578560014800894143284226174221851091757360766370784410651225105519425896855268791588710296627189352301423226998487376754139478863020242377797905241758063692184340528039252274510017754859833117928681255957385272593149495810506366071717128438242879226448394724001070619871181197240367791499820516701095954145091786696691676023825814065967823367337118754802196220869546065470143305656905415182836682857375304098360077476029816684187272152158542556052231982679404594055331962958264721779113998550351483833396711591209530667383666107618008443405283075577569939226281786614454121338308723593745089310910349937257121396041936508384415204468898055565786516025728389071655831112818735845086822487771655066435108098863584593465443725041539298112188455382062560279079000027293823098336657897957320578552079675016427016303567438356467230303168878177188912213171643057597918402082046717158758549368396650466829153998699825110428235343817304171495458647553958118427030730539556401693585985394919287948552543473593786076253000192773134318031684821529800277596594624599448508124482327079030889527231341081784526056591997434145404755065934030042407111769962374437757543236863127585545160104080712425431804304646299309137159158024212206683067516298279120482547249143438770619648509385607026131014982895164242297662032035310498365035977571886462472221185006280865370097211657667687993593903666518403586647616445723022399147141533113325021187134438024215348837835854281734460723026231762412663902368527462158702533308810446049660691676572521268242274645460927519733699537610114741088639729282674768487184756810404134301992331025622221118239038851080209619421228770512453933335430645982135456354681110137408972601570284488665268525412974958434687049494727559918876432570173694631646410165633889424623558866888370453791954149539923615942553571109349477857625397308788456417319642507215093235415883547716824676933657444360501923887920789194601152963455653943920774743630341027491114201245771127807684589240574013409268813949026698919364310900109081809583575342224124974157943904543706964407555157553481001254824132550805414349788097311092515386422994530434927135401664663422516548686721899780205993497048685289231768775140828677347381951878894376402630929538180685953532304088578659468102430457018157234106570749524061127436137082631314185971309887613215695165817146576913264343262696208980022617799588573937472175358462694490368423855792641296606546457690088189443452508527550372926983824833881587088159684667613481369181368297515198030246015801734380155599772744964201959426260777013635035623003147649179165025238009485367635183032999559112298235168417785863373833984083261308013066533441348007939304946218245528970306148985911805895310842914067334004)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [170161387038329267855097125557329796630,165508845674060665912307660524771843622,304684727642469888578887260,1034582026787847104762750624130248323440313,170161873984513550453480762545056587454,1393962082942531727809469644137502236024513,24015492136224988880823779756383939,85080734143402544896157597950016790213,301058541092115064814182086,10385831793732464303987615941828295,156867727846897155285619790820482555595,421297380602834433701608644641233193238483962629613590500554874816,4107749086650343387,291384330431837069465755612,231611678213667686020524827576268991907610681648121468852361489822271696838650,127329866736467177667661228474031817454837556397552257140603426444859852098793720767619071]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3027198615948325862444393898237070549951490029922932003217236460612037572348828722684268181587698285157960856601004090796098781968076872185039411765841601410222870343551086121654708777927674076404143061634430375616387657223212747445556598757458876297230011590760136207764530951539683415901703990554361355177509296190833488799074352722813003461927035166044894188112583310608351185042845066669959393091728956302470159014227333404264666731340796736506083314482122820374378897226321534622151316621384851976082402699844210038461776731354705566437252416105962206705257950522914646310612051135875365719929749926852771457011640548704078137630960716755935160693525537955679402192684562111617601598581728725291886057171323384595329677897467446419301463219445978410417296170740940711134923035187767787496729615626731322262887490025044313882409471097738942460973806334869600512043611585818228102656579935623561817704052386345622584517865288541658164323053696975579634374757427781854073977341918388684484446766440011833789341649703616301460031880907380123520614023788327617895723852074678615589045681170513801317863070901647495908581295016520849210446984345245178533755732276077997682352832625449217475489228573747916779794805598635768762355580299328042335025932476225703450902787483773106152147327527110313874291033451079039224881887514973701069233560704564960673365788653521318547109962957517171860653200211581141007214614200082047319297496522446894492435552911150585877308540020304636346721455289574849373701247388284362684852795903671970912748132588089125699575574211103027342949371928429864718191059846970174294253940003919140306144037822302970424222436853740707925430421973488232799786828400333838007416027013318837580867924180867037982514256940508646589437627697546933989660615436749834601465286059772553941882002283801199699815768004803425145315690568774444190659379667764219036045241742029745807283060634762183247536885027815146865799735754350090565795773130237102662276550055506043974899071729520089816162577946965977894384059900387535593922121318923959147627922134099554884564681551050817009192195336859682440549635682751507993187229647005889867069657291839134587554400483128996460367684042698398128216165508942892471995536201079711590161769007616057050448301405184622338206153199775925651211287008467656558753286998831619809839524347012628711999249456064899123505601073914530893016804366213226341355824520711415665870112204853776594435424323006566067748182050541533297288524208381501985446458540370785970359010811019327408003028072507404218355142231354504799217291404462323299849243258165563063177706065672278277056667443922923468626767097985630268800638415774874852375431799202805881878434933699731369764778970673192229614656957711332267859048937366000587584941299773295465913500619010894298587004375215046804052262576779938274388934539682273478277176549906770298049817658069750146194079660846871871581454816)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [307094610071945784262991944,3451282951439435571737957411623625335164205572871090469446595277791309,5493098630980336797877731830316297372817533807304050221137,204718312676459485080415180890381099091,231611678213721988273591762740036092523498991970626902166087849923061302468756,1742394607262351078466955332854769214038167,275662536672268804435386571,116986263029307291246060154489382936851,33059159596418252710164,3424288446766026818051229166208154105801319609821506180952645098578212,224881454268557399518650661,9991888210358904430477852478981365423286296884,93547479525074178317825492903999783751557324808503,38483182593996278707407894360739277966435653047412127360610205847577382872613972922064895679849354411564059468133,3451282951439435571737957456279564234732978029994141191255068035555776,257527470606111626542817729,1393962083348110575891734519281798090662342,1257898209219372878658545164743,1043088755103446406888041591008477623534990892788634916457075747535131379026394949979733107152,15543233679286337041850538301948396208026773809465296894760650630469345351758335222253,2387033727768998828933336572400,15543233679286336987930644967647116618692743635426035547486361785388200389551114723838,170161387077945767554866899919126209023]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 353382755608708860681950459924388278374209117232781425030959454247246082412929265162263957640086752302341447160841931045321938343374221432691025417158177644290796348134162903422655552931409665458373395227311464283788056150689801932159770693325867082875018920880281115989694210107028550532241799854509942189765442042572170847060021346274582694570121076183203720323925543100872601777078132947467692108321315455307742625244726925305963543666163415555710891666944538012039269791270189698461875759371403461448689438156450513680681350737084402566593753546892334637942400389284327759683847875548964969398925833583971538434407512175619151013869002279619606941442788936402180216927889917749107876191091065793945895562968648234613485727940304096827318412605005300969451273880260568577564661833563164423783993998824199154526328282339238975333545891502893643484852354372001982440600525356067652576717103313546606111714525792001755691271410256100657524593343720377874797692653090343487897336402736560402372483422489900800590759474796947547579854117133985074957826249228232223511099013614362775416799121849010120438889142078825036174297045832390626123035922295130455701613781099677628701292120288641056457389741757650718269343285287990886651402490317685074144086399460190205631882471087361839950495144471160846747841351207642226080490358657022746159473893961903486660349550461384390223593379073809947750218990286243591592574524914421745510692926982088638615468129855380383305772706841204318103858261230163894101694844687148789584160391484482689699061454552557746907319673745300988933211449027035211798014136675420904103777056939685290744387656670514867622366317013884707404580998463569868603649400500732623425621417254594666250888131810176153058328391528090566886771826766290429521412796310004734176381267286108093662517366071675075257958026381722976465044904526512158331952250582148425073053507671161028855395861363966750570181472090015427085055193700371574981947569558213218107483404405081978120967688826925876309179807384128837168947583720318889057036970570513040938760758971694631451613085159054207105540906367117212955881946094218204086361797753596948413466522445023781556833131114202491608159806394472008937761568477263119245806839423880752546984681883423290318008162463485846740772301544049744012992471305597728958942216559745166587849593348902753189922572799521006616878562740874065610760829384902746422261885607591409074197845743957725688825516879180718400107325695464352283313935171426668097527924708849862670343375853730000582636753425836415718355347533367969888912199826789634226065702109720480830832197262234430549129987773414446056243493163959641731898027788302511626620660996640719697514440357766652458016760322465519127117762095869133829878950815177674819968835047161934923376482004583900320676802451818051897227885939101728668580158703145037085304642123459654221795018606012149152519302959073096)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [31436548886215157981722,2337507670653596726175056699931,1677063053379229810797674328322232913535539,421299188408134225065668629348587077046411800107981596142494589650,287133369458513521128449748148562961109,1742414545682505729651963116889055664841431,1393958760278249887178221021078019966640863,27389041494280053649541433110350445854287030658644588148257303089995096813,8296536070307198445673000055500412241913717492,16771837452346297887205223112811298513667531551,28272734626135716527050250088249590586496076277888410925088976053787206521,7552694797959593759176882045674101012508735053203020915581,90623093402726339833058907257743038218361736307585,75530649170070260740323655273014688102664470653282162894316418,291385805829104797376521092,86238945395232227459477852180677871029363362571153,2387020429880185005392179798930,421296576054926462874565269390510392185926042404579641613840851859,5787388672718928907823869911151074815799559025006376461204,127330170204363795317580196175347255959505215801164096582340605379974563703450487480918966,689905912130747574792207596657560257386803741943350997967357695404501405992815288834918823731104768533442,224884112257237610619806661,187506403300871539390859260094423068936710848115196509886103728502790336754387850653639673,4288404439019196556581108196346,81852388351839405992624699009752836712457017533439]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1046789767907663539713792346741116259738320858855761947806513888511400156629494939410806935276848131840017222549062380836368505190614268315416460394489336365882980508143968966244436252337885613012783220886340553324277832877474954870917829600197257233409691217043469903082808465902529486886193879236501581063243917287608555589661513983315881691642273612572235752573654919481220165263469001018746141023929501267128224753620628402872230599418877301888532146337912479242633250041074986675893351280948748841133786225374093929393549987480958058778967851497622082499704863972477827859327257350971883717412816533542107597948536897159860314730076144797221474028700349722225610863115201666397587901811882531843917045001360041295292751526050057936193550438939344762468484124705070227747299577023449020996544540188146310843571947171477288756215342960693843189775738462432682078809456687670809684874706070552925099208735166886961754792693542428259375803320895432319317924337854165006755868657053587510401597017427558825753935376120218074954757965793967543323863955845371800383737261374472619054195904454191538526853526374291038927242758500663129783358578494224394345464958541056286275151223852759016118905613698478892026700681502894729764924310358424569658366332401577802738625988087763624067567708665679795954071209546471392955942498821575517485544757726380558166199623744676023883193118660417411990487810705638130114458928760809466823814067615970707523898330882776295658464649494544500812434563252771943676932024762211554485961590296766624735540409987518647679236322330687851040925618595839230837237125422648016827909811439116498180634987563404959701450920438878314325599530641885782653052569987384432635760908874861669260774156897056196843972436966997541912144826197511792797533540475717988923296029765945093602913469315171305264162592057725119038488959494393137973470718827237322107870285339243547454986274994769017558594034860765267882764283631797177801794392230868003936154693175207090132014587143251201665733663707571548636066067506107666275861632147097296691149023779845019595628771806864447678527754679325156894733279765333906767752545456347825374239427404766748972771529744814866826168178809091291079666071178034773446408522739758248056131581270117356437603798636448412434118429047878030946294393413996739231483927589463761445142848708313637516620318157657500337610218850182524294843828471421794220656975284927582134086763740119992813904322557957629443896626813281401299235953136417785870382330599234160258943545526160357063329822336894037123582142708010261907582004985609673456235831524794190445765035508912732255646193678233031500422341131550726648032803359739607602513670553469977077325046917824450658812185505374505416017290864216499026106579427325540686779746696488264878135152722843227374971514181473461499674755455871224435952037087237114813709960788690236556051514415954897072322642272452656)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [170161387127407751896923236530359444716,2535592584787088897419703756013,921959814204051972555771734071733675455733049170535665,309522645665370691153437938,276877220704646869425497331,372358007833314454061360372,20771653705709708188312412492735733,301054999191141112865400054,19148862829527799146794942837105911,20203617472906831408853541868872952,160191284693422927431311389523707372793,162184477422205975481084497907970548986,3179184781248035068031240807676,10304672454427731124352693495112957,9817855003816565987181850761929982,10142413177599551355144972179088639,10304702149267915897954249730958592,2227012525333085255161445475050470986949889,26043881727983312981501561618965762,10142165521884764038231549381879043,85080409446521439331226377345578444036,93547211872572327642808707081702880904859380163845,85080409535653122159773757137777599750,528244327348549238550060313045262900068501491643312827491686688010,2466261898843615314620559729932,37635591797640520967437,10385831803403871311273408169551119,1677063053379229699576203739835772177261840,3763488853160777663870545044753,297428074212398826846364948,29856974733472189105285962174604570,51426725808363558582013561059515816858010938965726724558726652,8296492514830144825862346626189842268800886269,5709649629272948716207080759600269734488188415]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 44020226644755773992962047347301170067093756802709794096257666885594983283305270220799730967822647462085866230539514987163168812454627634834952741308658568837003617934222824314433096934377845436834232293429840429947924523353175576838166224885442101194081750607134155566068349613080242708552641672255185002439251614542186721922986232811577231149394244131097096388065069581895458858333647540272148068814085649163250032718840739291768627526265962462573838125993075089395134463104219438805651109132771370359058505084734910841362787189082947826293553175462852652866892224041168223388078714951743616550932638010901874413673229687998917169339770454468363659592011325158435234622102601480706041030994961269614099809561277909311972822967991217654039384944902966552130831998117917260170657829275902649848524018965158187927596358603669075237869780459237944490016315001037359255131488537671206566811244740667790994901420767075131239940008805432034842461313579446541693175026814746389034215739741506344484834407738843898393815169681582982816748812941205249084249293173199273203397392543629276283163466595332592531617340955639918002046299766682962671319365985411249673288093959033819113269889986334033011418907777505463339546083605490623759724109164329641217952811870678742780879030451976762502915257689350668342192812142897877122792216281680774751520773102323689638296809417105722640899907735390914538105556087929000613264928537868483233576029233718969575298401328078795313087510447653638551301440690081496358208124184116513503705284863561264314425753873437497822161428412428346824270896949038863812917794649563963172144301857624012339817425544316440948117194386807864114419699511439271085647637523009027900253918272972346425637224776804513146425282486657244076641965501321804216465872541315857282490222950223495449327603691086140381289209244772772529366727567864384298085227408359744571575327578748503110088976372966258197545397867726634093564467227061530779446100088174952098401321159289931084531726089367154938992967610953785439357024959690667290714733205955098303393543894690069551739788040260921127019402344427016113310537484094380175964950299160456992760957150832497217601908332584625961782863500339050692397199085795192225393849929835378500450556043313304662915096966679086490076987736379280082154010107705236189891169618445100726390177850098798868461433015322652739159715369285515871473666109120420539647608514994979840357192214814892718919783296123898528193837425656421430543740567977544014796710924396242240305567913005157278233705491568526191018868504385466907412566418874183666324276328716663121730540493331046374614450423082775148577134990963057336129768415441985503104312742889783850607068141366371138433697522511368678687830087391401250210464261798662515246058042492691983841699587888700866773895132159148491114333100346923311930508830488787779303280726172845974033424458925604971210313714878593873199452516519563853337044698537936921537652449200047506)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3723878398533872721526152504845,299841053190673176907654673,224882634860178119077832210,162184964408033362116064822512645711379,3783299521305122776650426033689,299841053190673176907261466,26044763149757898079196285339706908,3723878398533872699523302991389,156867484299491729282378631419889788447,276877220794718876200478240,297423793991242609478182433,37635879973044040312354,309522645683385077314594342,85080734143383199721626390246577940010,3723878398533656460770491016751,1350384004144551538431012139152078054630960,3763492480381300689687587726898,10385792165138046678268707366708799,2535592584787088871020418606657,279289906697023172663289411,295009337021345648611599940,37635411631660360902214,469074434423568045751543367,30992789678531565876365894257452616,691536856232048340511687632346929394361929,137757279540889691803220888449577798779914090849876,10304702164988673973479291074094682,2060145019929785963570591344219,295012731564574960190137955,33832327020622881016240913838122596,2337507670653596796545680418407,14318407026049481629844376046253218470037202539,33502710378242754946668,2416744297419774144179230385773,305886127190564015028184686,766317930942230799525772519237890694545425660504221295,305886127190564015028184694,2307771719463964031825582892663,19148436933421668304839469230859897,286542871192773378943886970,224886326118754398749730427,276871464419600000548742780,291386101679595676981667453,224886326190768012322547326,291378574471240691735733887,291386101247250112754099840,291386101787682068038559361,305886127190564015028184707,305886127190564015028184708,286543314076760734558463621,247857244604751304465983110,224883374099200281192834695,284125019517515323575510664,305886127190564015028184713,224883374171275467416807050,276871464419665971246409355,284125019445440137351538316,19554471397849644839909911040501390,475135296908640830644954769,470299593630182313946130066,494478110022474897440253587,479971000187099347343779476,160191284693422927431311136632811693717,286549217611358059267237527,149555999888498851711031862356509861528,4050764683650226743725462726298,2268131039182451186747995203228,20690395310649797304171296187623071,2525681811507571404653572007584,19554471374874298144457635103385249,170160738060650326442259414433186326178,305886127190564015028184739,19148862829527798786462972049237668,3931922433533060162202924394149,156867484368849015726188503363394872998,19554570414917424438395199632582311,123625019072069288980102912087125272234,158193547971979802002879100251775837867,25962752094399687247816815367071407,15091123008167146522075523541247664,473926371881774099594028721,489642407536764278865209010,493269185067674557594019507,478762075232299007497545396,470299594494996603274602165,475135297773455119973426870,67964554416604606183363023745420819425160864540344,9612937585882617328735031900809129675224138249502915962554,123628346011261584748583131484214077115,4040861166878709478756055852732,15091162627084697228513195717699263,123628021304512022588186175183333795521,67965401899367327918399326068795279026128293078723,7871453871556360103935902014870936956966507284290630461125,15091162641593873603720533023467206,3882404841259740827436061075143,13738271805704414435562067565410582296844347081,123628508171475402130541597890008557259,123628021334218952768773451411726935757,123627291226918528204793380541644089038,123627372307034504798983732256141289167,1137511578159050561814545033555862273767404784795297489,18599834260979230348317324145848070723873842899,2221615859670465970354680251632694931039956,123626804300519518043879131563403650775,245252951054120384636087392799660189401,20122052026401085309649434587014874,2535592586705766480248910161644,37488323995253543347949,170161387127454904431232951523829688051,309522645665364093011076878,2535609513290716693142194071312,2535592584787070889605378647826,2436557382677474330521583986459,6277847119133411455304578867749434686562921255410660058984,278084522940507660618639209,278084522940507656860542826,278084522940507664913606507,33945864616761186133868,2466261898843615314612238231405,2387027691404330372971764721518,20284796636178778032761116156110704,276876482852898336198141809,276876482906941517497280370,301058836402119036642305907,3644641772358171363414600099700,9817855003816565987177447614850933,164842852383184686497463024529152026490,85080409416816924345767013384495048572,138850952104289473715214283056484196064546126964605,301058836456188620181383038,20689939689471629082809021757204352,229721734231295559160276865,18199477122420457229152794619392884787775448964,556773303957711676168945731573059457562190052284213162,1742328800658982073091122501507940919060396,138850952120631004237134505930211943110505870272429,8296557859014695723505421203383595072293349310,1388515571392111829451031145416529647380419,93547479481507397795976105473614539918160285804485,1312286335456019769651662267688977423443913,93547479481514712119657012753757620076181379164110,391677494243815128879490174097857392368034222842516609037910714327,93180007524429678266439763202497813733969634338782,70000534776892342568258492654797560188039334737392043998718246470673868485265998515837095503700731890,571202175259423078960896849540169012434530842529812709231474175644787957750241383747622563263787608352767]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 241397166258719819649170704600333779872813058498828093375565111870199264430421991857528391818104631427729375579518558564619741200020777897567842388267475686932961729190330659504039082880744575841287317995662797794843651970638188037004730522919192349012034067755625231542894128883111612123797864387792453219329494671805501748706457370305569009961318849823981795084512992717940880994147510616932655695349191303111200801908655921881297923473540629336953675398288986078507836696985963135111515786169901101469653004845492946363134453795032877826792621826205012775607153950514658464408728921917207922612270569495641526071990322714717306553222138143889551911777632663332175985701589706879298210224415921457744945488791222215200415573530188090738080700781228137637683492247397885620467023785385778459594188308084551724385016684839817329190568498808928065860571033304599496920287421326935492386104830209053563729579857931263409210283284047195586966413473097407347493745199197187150143955231094334900054546494218915366970610994574954438756378662985144404909998832222173554328397058606244817808958823942582631335312562643668855557850613369934844671245191731511403506789493615937011084082260642567721211010521170566505462432968034468858678776779343735461475074033450431742954075617118777860918413853775151343751855010404936311222143639162787621377639176421406964305298380584281065575595485554618902974207495013846789267631151090519223561075062514772183757623006658810118080196935102145986250055157554617836152337453423500525859199820321758499124655462061064865834050671066850229699781016855729293887300072773782037055311731680740080256760101694856508840081218323083468306239396154063697653722576073956414615532948650120840753724154210166171368008556395566981952279085609659187304192561499056652819808211123914460514402430007001004867360661524712504040561319463293061662610229437707259553265159855383818246127306585177267685527211628556306342143060204332847801955341698419233429726210408132591899445831460975964908095184449099668148088813547933924822971158924622692028660992152732382753421840112182512800340217687815788044720848229948240452851680553856574791327044445868750704562888954326194414399636505417699153447357000545708712170464021349972066184942375764402175338261910559735338533881894129486744037312531598408510611441352791612512013986061256324768755216220036359441562909553463010906553875569446617539767927232705496433990231407065138669100537330912282938601313062967486202182595865466173839512133092640774881548889110349215827956126614756991576124158709897491340954878486029037771998198353365701751264589637207633778660757870987101031914005812586337942793215028195961693144796814206879288046405340082288686462180630257986633773355503811253155795303861681480221646249594800577926330228699153740006750470034822488759360150481886404357414099919470267656471427795880874256647737746332196938239842075912699968526859026089069484051332064797749600586110095863008545517053736308431512302462025860763217939570314759990582220075096015330307519358099841164711856083196598465638659768450135987005820982467450004525846961062390479698132873844784988273434340178714844362564969619851917919330700725070415762844872125305331548718605985346698478276770667563172379555719777838111160188176115809380944542094470805811385092904820246814311184845817481972685264784555090205737867285669562527953867467947940017926549080456673627485413526721964889313936457207849264126045216767590867369518802081639283305545937365149009204321664392424543802684460057483919653982016485457118132646866291263024)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6277676490278754709715128314426397453737084518684308056181,3451292825471115779630330876993050710378179884710744217385234901280971,6277811183365911174540962053922775388692921483015614671127,64482950115791163874569892319010045531452783902022512948521260,309521759861331986184186176,421287737822114271903988896669411551497393958007994618810127919477,1137466999772209186710606040984872131679008686644275578,10527225903100146977695941619756178438542993797,3801447146244123015,70000534727997510468066079767980120820318179689366217166059230653991228482058593928705549743806523821,28162468516677306579032400205487352348174647245006733023222577305409169857,6253288276904255163069205465514595411593135954947305449931,35450550887686593168243352813303296972570213477933307913809502846822558168,20771564503901949682381392315230686,694495722558527798232366162366380016399174890613811681,2816403775356890036340289279527345840803574802984651453227610853263881881401698798,14052097644987203581913355352666917119821057056832394176639182562922071047003388836400023613745663]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 214809277602748585562989612456618529723934843544812930887956635620838208330519342063717250272093991143687831501551751649638956880867469221032222522787760392313913353623046586244919258702418014994570673877395150773587515852695216115578259177343801801402746097444423149980343660630144524883205354383638917928118928236168033481852703200308456546741167549229968415335838382670833243368613289703962588199693511237600891914386249412904403036138159020521078732951221186462839071236055614019485160344816965596704709937269948510175602938188356929495725595311760133944887446160920015228751478117111586585814648738131399599328015430037669827169594740239912257906667990779151161679317853803581794125430336206655625519058403700814860306084873651584303140360034993910537969172941011283768461434489889583930409626487016081646432452865845521299892173776695206356100882134316675830709642272443449238602208527091428180027912768292177369965837611098776782021849861360903160006442506233976790535362915763655166502927962896204857535051157643967870630455506710452052424653439147086346071853272983077325326426728672815739403158423462512578847580093505347171718086175820958181724932599525063274118226565068110381442343990209767502986703272539533530443719387489088133247704510077710059138743677877535254620261410027039848668241615409318826661827449058132637246406974013843480942099623407712567155958426030167946864398791634908735659892337334210727679466510396217701575573468809969414633099622350639670717167497839519644539380498158853850066520837168178476026139121676901891880239235214447756593584554063543315936020775170469818429044642466622332150669135869443079592029850048771441364296437745907150206608994595016685489435632281197947890034799716358666886274730058408127450827989234666710414672542651108358644966835850245280701156320161997596635275217995109891518164611548630142898155052466208969922445366938153323351066734433263325517934686034576873707312204756141806912508154674929900984965127658071706945165850110690007731628523956129867411223504933527503131138901536281234165237860300066956168093693228163056825079872307815990674860349310113494005695853976352675674373247524312137819135433920583062312268025514947359727002133813259664877641591214058496098785812910846084265391858857453292425142754739173195058033486014877840736388157900383133529883894240307179547055448326965818436880466104444892883024046912643469393908458890831247162383244346159515390918490488173383809981003071422669534504081913659217502277449299763503626777959294026077680187839110470096062568141214346961892216250617890261182214194966993747268331087523226438634006615926871650970021701925768872786919246539413023621304715897889231648930408488319902513554961796572949721887053287011202772373314001025721005619987598501620522953)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277676490278754709720446119746685965405837355925613357861,8544987154387658514008382974226805739313966382920361307197702900773297373665328604672108576418718,1307903929167699874763308580787670655266529029574433811563301131207525134163554239795692317628,463021826918209670554474235652630911838339615883363797014378178445300649226629335358369186874668263532709562022898670,58515298869550571223295472723382414549909340725615438515529412987031481077983942389443963125240933375]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6709910937474111093340128612835137196018754083109207953919529980707541016195218362902442427937780305351357655637376299239123015981187747336829927065026333193318453020217164752947076841183728792278552089375894128621938037612494407333546906388347567577736301716617864784834067752529149510171158642085706085516949257760749476846553958255045733598130107308717437022889331816332736344098221696971323605492941608572970720957072049711598599568199079356203365451676854716652790491879265253789992264600344220874939530686643564636135011228353051594172062997918841046056280052979933176927183306800517805527505428695712008497857530913050755973107657245307622440747986932783714164671088124840722955484625336414279335690794079778745738868137024614599947656786561075457107295618901088159568215090733066494907926365788258447534364057595295235062648569608708993899362786150901837390542726500297829748212418920385405515684819159143313695806845009646416412596200683825024664010203167164162369184580154501253321812216072640962843588271128527656100616217395258810913765993319880149763145973599250274528419153125377875218691667560948712861119592625577568050658267812222668208168690197408053806811502790931790120311262848725538180324417079526914802652344531046282311853300929097100326714966224118042971842133670098719469592804036048825547326114274773026654540832808130748710791658201947517300537548331030863954852142903896514374496062668023058214854488643234542121667535331071025946450682740859650107635862333697061051513671959610443119303153475689478890402458320833713591862011076104727166436642050704916902185782105461723644326198225207708572254531958502134207635901457243257259594954825551764897052718198831338756062297039624734833787459810328613387201276355978945580446260671578774516066989955747980558125190287833913921002186958202164473155326521791726753607192295905546265471950365684076265684459464755502478905485450720737528471568020081374285605578994583434393001866402195824131892814296331301804593321231111687907281043418642210974408996481653930093071051553496034112785635602023259430055109353050642688551457182910048722846187282499316599163928148620199676004421756937819870070844611985406971673925078478124925088691664437612593957021807411734421422447377613379225070705647065330517823312356634718556441490436321217993093250731281661927928972396467080077571321001953169794948653540968620897602186354565344619389539074626246165546713314230275473224927124164777475981149513750559776572087741716961598851978341437421629633353402823745381158331012277950399163744339493702283350909688166271800479244796941701676812898169698405563482560643088861627768111706970428938854351780769097670686855482641260133941435959692296780111560048685153138776466649275933496804094471922703676548466808)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [766317930942230799525772499319628595426890198692441204,36454369578419421523062,3783299521305122719464814521477,231612230569055002602832940710419626961483459363689234886720998346675956526265,33945864616761186135228,309520579377813059704040638,36750364191115850886336,34536232493510022737092,291386101481437293377367238,2317690958323325848151220104394,84416120086082913803342902408424959180,301056475002731208518741206,9318494848278942202388741815980011038450045530250297650393,37635807906653909363931,162185370066125327062785823307210763487,20203726411631174452470423276563684,301056917940763958685019366,170161387176995478250344712990541819112,165508440015973535340555447335063989493,1393962083753946955408824675698277474970871,307100070974990454456397048,291386101679666080086043898,1393956766030548583309242237234164732341503,282921849910747035141483777,301056475146855192687619330,19148892559436278196886993324813573,278086146560290305817259270,257528651251766743118195976,14318407026049968437385424629192519801647049995,3050424504739119251528302046477,306089561784857590974300532412446195938145918698665827141965065518,443703226391408370226375983,27452052210267646143793,3723878398533314187198811385138,35450739635292867769319079337669546387998101202565005735446098521584479551,14318407036684603828876869458523040495712251203,696981371668389068341547059902327607143752,153831343903270100692453368379086699705958868364630,1125538956746035802450164297335363158424412221627575640,152369842265941855986971210601508250025752828095845,162184477570773288781391493674276040039,6277847099037630093972676402378862285648045746723247926634,960870833930219747226005060645007326718201261741354356,25962742190879372964783418978610557,170161873984532899022014758786952473989,3451282952444581007045399151620427550787379699967552962900487626862000,231611678281121854941468362226703273341957435643997607287770996706735872060859,170161387127454904283713048727825231306,28272909946426007683284712185876897096049808681395335278634272575796325873,20771653705711036353821947369172470,6106198640554327133662783894024072097265118094194867973631]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 998940311051102109272352043406201003903466374319208225519730323101361833914090642178854896391595563534554397678978497857155646924541056809749532239091679494500039347804732590719802436776178110230018379721599372989288804014366222789903336082158366942596984981497931123729964839573311941795288789762890760309386239186566144938323291466846793092333884674015795903978925965900961121671242754965496673427205947038694105561056552408968174453687117274196536009419587009666274133169186710673926275731362732770494045762827922515212842074278160065394622913257782198204236680394360651368446272511093600914710417246156929812221953577531230389778146051123321795885355695174485762692913675492861611277640612868453623031519006899443360927880131868348434146136918821972508365525531165248976497068138142898070251691789931200527960413825148333754435162531147164558151160440631400223535902483640505287664135078114556678720603969622575788080211143163252654381589616857813228697803483875087854588464032455704459014552565352776371947388517230970003705770323394091957184671927941725281881053146934497808145859758569966419883399190037106527854809350967104977904900105948164560113775344470673114988505041421768826327334762699840199787172473834637635500178718920115428158377268382616155210738806508637651296053538456895105803997502911457133139029548472198122284367693380181314626435748556964939426425843336827970734526795334030778878221127120414267314761869014003831849026907197351778531536768867922214187101092389500940035981698047344252490395732596204465013644879586472096531647556983166090018177832197642730475164426258819560631343108036938733066496068767233999846678128658593314375945173320084486896384969703973153578887167510935928180554113618897109391656086598557310072771668111809391247712038615882763893900607414553000078301961999141995670412056338211211315089152681455684197239831864530628635045329670589429502377974176118817788668785378433696937682785886438387032068691449982739007501184768085926961288375114872784681477745653526597290337842660268848276576347290422161188954174635332542946698517775688239730462105144210583988495605908911893274749769842315572993418680086995157567298804285064090232656150195552144260994998268322886318111746949909294968945649239873155637942626871768882154566140804738132240770799579215234672490676593728058749406364017224888827859152862993188551630185416152296019435744717301221160181490962876578101920563394062100428334551921010049039864393057040151326349584804469397054607614049199324681195826677724915849202535311507992447263732990119802227982411879372498232359522278856305934086471607925091099987005077347664794974049867542810746683380505941988579562905820163103004403731546817069285432497751426555390326626753483374379904889754933520171604198166883691224963609921939620505108242616759165998513253610920622655605039393618072195640008453696498007457876679176759478293888622702458347743779223408657755953750452610404930668630028555915554368183392156065300017788428030750464814426298646864)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3763492480381408793662777601646,36454117244881982008945,89162127075862932538503485086321985666362383937140,170161387176978552846058154231263473271,152369842265941856717296382434556239656734931463802,153836785600885231371071275820128882020984248643196,17083383587478823604677534480991456423245557375,165507466272093685408272872045440478853,272039156062743549515214472,2070082396070498716730705915529,19311191453972049925354594919853706,20771524945434970195878797012446859,20771544757314844211622621772328588,286549217034734579242905229,286550102478450117301382798,308311357527462354112818832,308311358410192070333247121,308311358338134476295319186,281713809678963120021515923,288967954117817928611868308,281713514026654782403194517,272039155990685955477286550,51428123552052613509920921664330326829455060602479254168710807,20690395310649797304160315567320728,18256199101927843633359230940360345,252692947072462932190703258,2525681811507571393672951705243,20771713111114525105757118049103516,18256010887887714488314754084777632,170160494651914738053509667842826841761,2287990064064126699560773693090,170159439808130008918718502450570800803,9244707590551378426247524177962714161311208434218638847652,170160494612300656796918003583602732709,170159439798244622491603561307245981351,20771713129249887617084895658847912,286547593721256092802363049,20771515041914655912825602703175338,1393953442635971234255861732100035053432491,286549217611358073763212973,1393966070626449728894913121088437937909423,170161873746816973651933073543383559857,308308849310788272138170034,11419370055889680845812871962620094369075375797,162184396351992309980552045510449245882,252570520524683824658110281967652908731,51428123564025234922935678370254912979066851099500653560770355,4314012754481924481418626045947978168970822210668713164940002446028596,51427633054704313508065698588963214767302196368607854011395952,75533640903710167286225783876145421408078355620018318487498615,4314012754481924481418626045947978168970822210668713164940002446028664,35450820498674809731872238901560700529145406206729780516947434967842205642,28272734687019987823270239485114821491169754065912514728291990803737522171,64484470638732906834326219961061726210169363966634486770839551]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4525960832716546384248430739489407996055823700776112301610412793012624324324427645785555136306597454975452508971863604508352894874324723074507759766701305529441163321301609956413761085878013226143902815605184348046346823656749471610047566884131329929610646100020849199350218148015090513677491675185863789884791176272032084190464737655323928965997054858939486681512632332886886617013991348622399712788233468646861636553673688870892666865864706150555047455905098951455233854625200765042608070597105164281019231196744399839114833818230498110854692913293329181960520043678948785215244115884621242660560015470545240077458785056925830851954927213882152865537198149133951095364380005125205199171411427503432289111725846903580628939249476307470413660628228388401497963739732054539424419423814193016917658284636742041551256512075519174093846370351987974337346387762533690309944511173661089985723639915475887048373448198376797010456210681466027808045615551295037056870180877025818390917116867201709175820311965113705859012893430406054657968043212652561871020591701343958314666383301613444215187780627193307025139496665989799769747783873013082211604127726349439317614439274273689620042445604071462589865514788345960080759212629939806204232089272515724832874727675714507806895549000782057262075635854278557571441934385768255061316589216965578926798304335919049657256753095352677632411922219453285864798477159341481330551151341358368672255556366950501770606496957601523952275959812996730068554723519455598275821825741549376739389496346571339605716389253653437159514986596044240188394163165193292475075803408716947247731320086700519201163576784556308148150869666825188628006043229764257492444396335042175635316573036398530176587559804016314320673519652681093460673676240030030146432511522654161584964388938528021227522979644530957069068321288254245336231886558823328738082912375817763796868800854520482553374998003858004813534439416971995929047721980062776091084254062421155545249004287181727540246490387656159756048684394890284449383868276985268561130922303229473263849226452772382194409001593658162786218793529641745650589715963104608321676237465021983559261592407365336439156198991723155658840071674026636056060136127488640787940082975715053742858916445693197395349972284617334922718350384973783112437607833394609508603667779002053685303307693487048304573377995161759840318064850853752444803128510387238312906414676105732915292138933470083251599401662194078317312433340711605768808141614830915049147242185487010635794318841483314222655516588261306606737029545067301622868079106465867096347104960623393579341028682826897408561912583307807164887004424949848095748092797882000534652559595450849654790429332016415046507322159918114823102136365478866169600039273159813703407664016734183768337274360912791115501347852334018233411698147405262959991658750697731004070842137350777437720151254015122454811258528461525199755567021728392029119166146159545123201171217434054370996101676261202179128301946645500811949144893793956993885545257416007595272117036676707020878703076081912749115149)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [11374719555526619046995744306406567028088189207,6277787238123085145027550204750532984920597232967394570587,138854074883786007773264580621218324976745282384336,41966770041572556355380078096730713623033007907014851088084440928065204698,421300393489091722378190255474468544474360402814621450487230411255,421300393096748917577436629408427768914798278728757127695232446975]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 362853879729760890590732953327221468249513703061639085538112895159883185560601777395738422834672070305401358335484196599720391557008804193299785601324816935443011848139806767208368928254704742824189378164862556951961833794791572887585988186883833173474989767938455108915238332024985163439972677212385207893369887270043353217436398002847490093477417444392786286201491056828350069423744811631076137555527098469776229414308113661938650015842914145851402966101049016281166617400251225898043981136687087056079110652879659550486451143885205623794560409818532669254911505778263300224276812096610742554078537327923130419281029256770649720974984466184870961000935311534541044548204771878625635858613338378580252966271910605201404823618350736313609501134879491252650372208910548896862846755198034590456479233714579668743114919143716923797677431006627356938315182409519197128526484903433659262353636197109581057043222461352534312979302642103964362807109504986808061332652312424113635693031647125559833394131183455299302606767133094025816116955366564819439772512224689759392691008933272373433507841654184008110875434812852685637793397877399184361523485028926721058659082255070599009576459087548699066182232399764715689198401057032515188493909629423897082575006308407851815167997485892815330102655630878251638047380688447567576538048239687882730258650462704524723069470876048127277192386951007988857410463661061306185306315232186998012363118397862365723608825607928790733202574196548656259477652843261479975583820222505826718852570690370749515148212865682225509782432159961834215472333801889495670490231769889563299369831130045973035827464841695446150583639060009699732679315566396862411370011861784154433282425284686127287838159282248990425578522182397801972961661558868665573321173916650432809751200439081673372306910386890906664624171974499830917594089844085053962407111667269182894298393677938056451085064891031867083989399104546343232506358377732311455404867200849389455219310576841062300007112702626037357201969944525994755158951344610671550768834860273328491416805656344766819991751008064417136005445295895286734486320009501160077163305633344416312066859858401763566102117260769445410903248742754138625066896299676882913477433501403970093205036589126925635625009743744785441353223900227226757392230336435213937954458087930171905778983968405459040821759223327827969646383411470571226677107314652959693653650821783630425517813212372402895953867427445996270990072564757791200208283192745816421829699978113121866553583356569768439897305990808217002308462196444873414369281728707882605057284562166080523614783109591421283518686815210806166393874703976298185336029532735630497645287592617563058505152820693006162349980302586046314053060039388312027315409)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93544669304471533145235900795853009944706477765579]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 460 s17 12800 (Replay.Compact.unpack 460 12800 3708366504525275407033042302252527990211631937607580039899773859910084492418969483811222278619679041964170220608749856597377847099271010090059504073974600854257846046866281168787254047397596963821892933390912606467662253122715700012337540919132403462759611096595598206272475297682429526248658934304368087753306200173496044879040537063491096138960716289125236875493330943087984377765378972555716356685772247648718944737638514599036017514033299413503887038804364967915937570971761688846679333498446027971517591315046712724067173692901759409545340045010860402077299034581317174924329585353740321999264701775821492854228167590906791521948285751830319463400174828533490352009330553924608643660942891685035923634949158852541552389108956960932128193602753600397550269926502473095252514007431304767642180921254327506908209587689363473683367126204845683764625751270254739351508802296667217398765009949323053232625784405458510187396376369411778680424991617326661114234574536705172171999196229864970026473052673162339432790072740842283007503911785272536049637007619707853934397726949309577648924589807816120111842559444708351714465308395354136630459504057631036503626492277804767568627720181714045564526651352558743780840571443564693590865855264079056745501065688609228084496679185361477299215256847525264219408391875380524304868145805867435372202872040429603873250733459671901205897740015086151845275328176863408198278647267712972237823875008339977960778520471485770842546959681047570269469884360870170617786723195768375793511526720775779124492669307563033944774579853631607506527187925745772393381744082925997068573287154352835473128615331099091974104375802363944428573942169337717075906761147944260724241588429879535418196930653560664232472115250685285263591930573465192290315263364359982519358794706351587413290272240572403712575674688930816327134922262254423449688188453320562275556334572215491850981898471537597681631910585963053652698598774180156092534330892084502016316958298520298783109080758676181231036398983856506681042209160117808233940038123057666373495156007485815183507409821497397378587850519146259055430392649378700684969026476125838873582106957245653415273605328968061654511881635723262970978131570759350112834310193934613143252024604549174355990544410314811081422042434099483004291534930254078777113676795302979574055805674408994929067526226740454984837024176269635132915743494127496600357104183347339963414722196949146351922212289538476624900532996930731421033300606)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430743064514267374571764558677622788798288462254622145249280 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13259
  rw [show get s18 13259 = 115792089237316195430743064514267374571764558677622788798288462254622145249280 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430743064514267374571764558677622788798288462254622145249280 : Nat).testBit i → i=41 ∨ i=44 ∨ i=53 ∨ i=58 ∨ i=65 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430743064514267374571764558677622788798288462254622145249280 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430743064514267374571764558677622788798288462254622145249280 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430743064514267374571764558677622788798288462254622145249280 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=53 ∨ i.val=58 ∨ i.val=65 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
