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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 2348965891) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 37933755179011) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110511187370117) (leaf 7379454313395251101828))))) (.fork (.fork (.fork (leaf 7379454317793297612932) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 95118293049477) (leaf 112710479093893))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 96217938927759) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)))) (.fork (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 97316511015049)) (.fork (leaf 97317584773257) (leaf 114910844559497))))) (.fork (.fork (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (.fork (leaf 45631141994499) (leaf 14844950634499)) (.fork (leaf 45631544647683) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 116008477155459) (leaf 116008611373187)) (.fork (leaf 7748434236364146507923) (leaf 1220629))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29138736029715) (.fork (leaf 46730922074131) (leaf 29139004465171))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 29138736029701) (leaf 46732801155093)))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 117108257235091))) (.fork (.fork (leaf 117108525670547) (leaf 86321931657349)) (.fork (leaf 117108525703317) (leaf 117108257235077))))) (.fork (.fork (.fork (.fork (leaf 117108525670533) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (.fork (leaf 87421443301523) (leaf 100615582834835)) (.fork (leaf 118207768879251) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 48929945346069)) (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 119309428007063) (leaf 119309428072601))))) (.fork (.fork (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (.fork (leaf 32437673631771) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826))) (.fork (.fork (leaf 87421711769747) (leaf 120407194837147)) (.fork (leaf 120407060603027) (leaf 8043618172539877081226))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 103914386186389) (leaf 103914386186381))) (.fork (.fork (leaf 121508719730843) (leaf 103914654638229)) (.fork (leaf 121508719763613) (leaf 103914386137229)))) (.fork (.fork (.fork (leaf 121508719730837) (leaf 121508719730829)) (.fork (leaf 8117288054694580748428) (leaf 1302559))) (.fork (.fork (leaf 52229017165851) (leaf 52228882915351)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))))) (.fork (.fork (.fork (.fork (leaf 122606218043535) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 18144022437905)))) (.fork (.fork (.fork (leaf 53328528793625) (leaf 53328528793617)) (.fork (leaf 53328528744465) (leaf 87046201075363972919820304))) (.fork (.fork (leaf 88521357631641) (leaf 88521357631633)) (.fork (leaf 123705863954589) (leaf 88521357598865))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 88521223381137))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 8265006124671624741008) (leaf 1335331)))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 54428308889603)) (.fork (leaf 23642117529603) (leaf 87650737709102135901454371))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 55528088969251))))) (.fork (.fork (.fork (leaf 55528894275619) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (.fork (leaf 55528088969221) (leaf 55528894275589)) (.fork (leaf 125905692565667) (leaf 125905692565637)))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035683)) (.fork (leaf 56628003282983) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 31339370061861) (.fork (leaf 57727649128485) (leaf 57728185999397))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 1400875)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 129204361732267))))) (.fork (.fork (.fork (.fork (leaf 129204227498147) (leaf 8633913991695749628042)) (.fork (leaf 103915460059301) (leaf 103915728511141))) (.fork (.fork (leaf 103915728511117) (leaf 130304812916909)) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 8707655931444491223180)) (.fork (leaf 1433647) (leaf 61026184060971))) (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 61026049777679) (leaf 105015105904807))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131403384971431) (.fork (leaf 131403384971407) (leaf 131403384938639))) (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 1450033) (leaf 26941189333009)) (.fork (leaf 62125695688745) (leaf 62125695639569))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030849681) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 8855301943827497287824) (.fork (leaf 1466419) (leaf 63225610018867))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878470707)))) (.fork (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855638)) (.fork (leaf 105015777091763) (leaf 105015777091751)))) (.fork (.fork (.fork (leaf 105015777091735) (leaf 105015642742935)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))) (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 31339772813337) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 66524279021593) (leaf 136901614297241)))) (.fork (.fork (.fork (leaf 9150449853405299277976) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 1548349) (leaf 33539064504349)) (.fork (leaf 68723570860085) (leaf 139100905906333))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298023808194401697964) (.fork (leaf 1564735) (leaf 34638576148511))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 69823216672799)))) (.fork (.fork (.fork (leaf 69823216607263) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 9371810785588751483038) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 8412670170696942895236) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 40136939708425) (leaf 48933703852103))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 128106595147913) (leaf 74)))) (.fork (.fork (.fork (leaf 202) (leaf 6107521035)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688581) (leaf 59928551710789)) (.fork (leaf 59929625469003) (leaf 114912724082885)))) (.fork (.fork (.fork (leaf 121510062301387) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))))) (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 101553901350691461298487368) (leaf 123709085556937))) (.fork (.fork (leaf 132505178579145) (leaf 114912724066449)) (.fork (leaf 132506252353741) (leaf 123709085556881))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 63227757764691) (leaf 63228026200147)))) (.fork (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 1744981))))) (.fork (.fork (.fork (.fork (leaf 51133264076883) (leaf 51132995624981)) (.fork (leaf 51133264076869) (leaf 51133264076821))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 119311307530437))) (.fork (.fork (leaf 121510330785989) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 48934106587207)) (.fork (leaf 52232775721031) (leaf 52232641372183)))) (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 48934106603545) (leaf 66526963769431)) (.fork (leaf 53332287348761) (leaf 66526426882073)))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 53332287234073))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769369) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150562459341049888920)) (.fork (leaf 9150593986187843141784) (leaf 1794139)))) (.fork (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 50033349713947))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 122610245066955))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610245001371) (.fork (leaf 138003407790235) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 53332555817045)) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (.fork (leaf 105180088500219139439820828) (leaf 123709890978005)) (.fork (leaf 123709890977949) (leaf 121510733455517))))) (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 121510330736797))) (.fork (.fork (leaf 1826911) (leaf 53332690034719)) (.fork (leaf 69825498701911) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022))) (.fork (.fork (leaf 123710025195735) (leaf 140202833862875)) (.fork (leaf 123710025195679) (leaf 140202833862871))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612375))) (.fork (.fork (leaf 122610245099679) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 9371954918371161129118) (leaf 9371954918370892693662)) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (.fork (leaf 53332690051161) (leaf 53332690051105)) (.fork (leaf 53332555800657) (leaf 53332555800609))))) (.fork (.fork (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (leaf 123710025179345)))) (.fork (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 1859683))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 106993846205060452603936802))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606435250403)))) (.fork (.fork (.fork (leaf 133606166782115) (leaf 1876069)) (.fork (leaf 57731139264549) (leaf 59930430971973))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612))))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 130307766132933))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 61029808365639))) (.fork (.fork (leaf 65428391780423) (leaf 61029808136231)) (.fork (leaf 131407277777095) (leaf 135805324288199))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 57731273498665) (leaf 66528037642343)) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601))))) (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 1925227))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 61030211084363) (.fork (leaf 59930565173323) (leaf 59930564976683))) (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407411962059) (leaf 131407411765419)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 68726792478821) (leaf 68727060930661)) (.fork (leaf 62129722662989) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68726792429645) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))) (.fork (.fork (leaf 132507057873069) (leaf 130307900350637)) (.fork (leaf 132507057823949) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324327))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110620845065368920025317422) (.fork (leaf 110621361574202983892762670) (leaf 132507192090855))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))) (.fork (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (.fork (leaf 62129856946225) (leaf 70926084202545)) (.fork (leaf 70926084186217) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507192074449)))) (.fork (.fork (.fork (leaf 132506789224625) (leaf 9445818464107210014928)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (.fork (leaf 7986896995) (leaf 7986896979)) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16309313715) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677))))) (.fork (.fork (.fork (.fork (leaf 136905641320661) (leaf 134706483732693)) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (.fork (leaf 69826975260727) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775325369)) (.fork (leaf 136905641238745) (leaf 136904835801273))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696187)))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 2072701) (leaf 70926889492573)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 2089087)) (.fork (leaf 69826975227967) (leaf 115457138711704186634747998)))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 140204578693311)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))))) (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 3162371) (leaf 3187075))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3326211)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3178765) (leaf 3211535))))) (.fork (.fork (.fork (leaf 3244303) (.fork (leaf 3326223) (leaf 3375377))) (.fork (.fork (leaf 3408145) (leaf 3457297)) (.fork (leaf 3358995) (leaf 3178773)))) (.fork (.fork (.fork (leaf 3195157) (leaf 3211543)) (.fork (leaf 3227927) (leaf 3277079))) (.fork (.fork (leaf 3408153) (leaf 3424537)) (.fork (leaf 3490073) (leaf 3244315))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277083) (.fork (leaf 3326235) (leaf 3490079))) (.fork (.fork (leaf 3326241) (leaf 3359011)) (.fork (leaf 3227943) (leaf 3326247)))) (.fork (.fork (.fork (leaf 3408169) (leaf 3457321)) (.fork (leaf 3195179) (leaf 3244331))) (.fork (.fork (leaf 3326251) (leaf 3375413)) (.fork (leaf 3391797) (leaf 3424565))))) (.fork (.fork (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (leaf 3359031))) (.fork (.fork (leaf 3408183) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3195205))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3342663))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3490121) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667)))) (.fork (.fork (.fork (leaf 3244369) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3473749))) (.fork (.fork (leaf 3490133) (leaf 3178841)) (.fork (leaf 3211609) (leaf 3227993))))) (.fork (.fork (.fork (leaf 3359067) (.fork (leaf 3490139) (leaf 3178845))) (.fork (.fork (leaf 3195229) (leaf 3277149)) (.fork (leaf 3211615) (leaf 3244383)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3228003) (leaf 3342691)) (.fork (leaf 3391845) (leaf 3424613))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3457387))) (.fork (.fork (leaf 3178861) (leaf 3195245)) (.fork (leaf 3309933) (leaf 3211631)))) (.fork (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3359091) (leaf 3391859))))) (.fork (.fork (.fork (.fork (leaf 3424627) (leaf 3539315)) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))) (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3441023) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 11678048302))) (.fork (.fork (leaf 12885426183) (leaf 12886007872)) (.fork (leaf 16644104312) (leaf 16912539772))))) (.fork (.fork (.fork (leaf 17046757502) (.fork (leaf 10201686040) (leaf 10604339230))) (.fork (.fork (leaf 12885426187) (leaf 12886040640)) (.fork (leaf 15301959780) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046790270)) (.fork (leaf 105562780467216) (leaf 95667712540696))) (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 116558433779736) (leaf 123155503644696))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 139648178307096))) (.fork (.fork (leaf 105563719991326) (leaf 105564659515436)) (.fork (leaf 116559775957036) (leaf 125355869110316)))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 105564793733166) (leaf 12885549120))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (leaf 125357211287616))))) (.fork (.fork (.fork (.fork (leaf 131954281152576) (leaf 136352327729216)) (.fork (leaf 138551351017536) (leaf 139650862661696))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 136355548954736)) (.fork (leaf 138555109113976) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [8, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 23] (by decide))⟩,⟨(m.upC 7 1 [3, 15, 23] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 0, 40] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 0 [12, 0, 40] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.sepC 13 (by decide)),⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)),(m.upC 13 1 [15, 9, 29] (by decide))⟩,⟨(m.upC 13 1 [15, 29, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [9, 29, 45] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 19 0 [17, 23, 27] (by decide)),⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.upC 19 0 [17, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [23, 29, 5] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 24, 30] (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [27, 30, 10] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 35, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 41 0 [40, 43, 45] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 0 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 39] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [46, 43, 15] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 17] (by decide)),(m.upC 49 0 [51, 53, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 48, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 63] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [58, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.upC 62 0 [58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩⟩,⟨⟨(m.bitC 7 1 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 8 0 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 12 3 (by decide)),⟨(m.bitC 12 5 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 15 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 25 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 26 1 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 33 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 35 4 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),(m.bitC 43 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 44 0 (by decide)),⟨(m.bitC 44 4 (by decide)),(m.bitC 45 0 (by decide))⟩⟩,⟨⟨(m.bitC 45 1 (by decide)),(m.bitC 45 3 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 48 2 (by decide)),(m.bitC 48 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 0 (by decide)),(m.bitC 53 1 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),(m.bitC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 56 2 (by decide)),(m.bitC 56 5 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 31 0 (by decide)),(m.pairC 2 1 31 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,9395867649,36243148802,37316890627,39464374276,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,151735020720140,151736094461965,81369497767950,151738241945615,327691245096976,362875617185809,433244361363474,362876690927636,362878838411285,433247582588950,433251877556247,50583172648986,59379265671195,182524567982108,59379802542109,182526178594846,464033908625439,464034445496352,94567933251617,217713235562530,94568470122531,19596021796,57720213542,62015180839,62015639592,57718050857,62013018154,178140481753132,195732667797549,160547220000814,195734815412271,230921334984752,195732665831473,230917037920306,459649822396467,477242008440884,512426380529717,512428528144438,459649820430391,512430675628088,512426378563641,24427991098,398961164933269543421546556,58794086461,55033827390,63089512511,63086891072,34536232497912903700546,178141553659971,204529834561604,239714206650437,239718501879878,459650896138311,486040249208904,459650894303305,486039175204938,521223547293771,450852653797452,521227842523213,21745864783,25503961169,29798928467,21206896725,195736426352726,208931102888023,208930563919960,477245766996057,490440443531354,477245765029979,490439906529372,472846644777053,490439904563294,543216462696543,208932176760928,204533591281761,208931637792866,200133397287011,490441517404260,486042933760101,490440980271206,490440978436199,552013629591656,427975384820241810414702697,244119233466474,261713567125611,244119231500396,525629111111789,543221297156206,512434432610415,525628574109808,543222907768945,525628572143730,244120844341363,239722260697204,239722258862197,244120305373302,525629647851639,525629646016632,31947657337,33021399162,31410196603,31409672316,33021464702,31947067519,31946543232,31945494657,33020809346,33020285059,33019236484,26577834117,26576785542,22281818247,3664450022650534889795930886280,66311590025,67385331850,65774129291,65773605004,65772556429,67385397390,66311000207,66310475920,66309427345,67384742034,67384217747,67383169172,60941766805,60940718230,56645750935,302267762492004626020765848,274910391472281,266113224183962,266113223659675,266113222611100,274909317206173,274909316681886,274909315633311,257312835670176,257312834621601,257308539654306,556419732115619,547622564827300,547622564303013,538822176313510,279308438048935,266113761120424,266113760596137,279307900653738,279307900129451,279307899080876,560817778692269,547623101763758,547623101239471,547623100190896,560817241297073,560817240772786,560817239724211,543220758712500,543216463745205,279309511921846,274910927491255,274910926442680,279308972953785,270508584964282,270504289996987,560818315169980,560818314645693,30507002302834934255472677865918656,3723878398533908715133967536322,35421856170492501987524,295012731564574974149791942,251482546378130106297258184,311907879299243541086212298,23909610725211147210955,2416152781,4026765519,6174249168,10469216465,36780085459,38390698197,40538181847,44833149145,3490025691,4026896605,7248122079,11543089377,37853958371,38390829285,41612054759,45907022057,120960507810026,129756600832235,116561923903724,116561923379437,129757137703150,129756063437039,129756062912752,402469311058161,402469310533874,391704363136410020340699379,31289353326164871090420,33650536567599693697269,33650680682787769553142,394124871286943072905269495,33945864629959086248184,191337842970873,200133935993082,186939257491707,472847183614204,481643276636413,468448598135038,481643813507327,472846644646144,481642737668353,235322603573506,222127925072131,508035851194628,516831944216837,503637265715462,516832481087751,508035312226568,101210296586,2476167837747515523381427867915,110874169612,111947714829,110337102094,111947911439,110876397840,295010370093067964573847825,3733767402735228284338795843858,25475964284228668315065503156441365,473913975381508598435877142,2476177510334555939557612818711,494455678061052546466844953,2416750342639204063090515775770,2060145022143449308805405741339,2476177510334592010144664064285,113021456670,301056917940763964056211744,2416735832577565334771339530531,291385511383846930658562341,36750364204313750999335,20771653705709708026163038458679592,295010370147117758516138282,85080409585223917500413821525277937963,278084965896596592349352237,33650536567599694778670,291386101679666085457367344,2198811229291259196762999066930,102823137588,232141651959884472465232181,30830500685095895032031022117589304,102286266681,113023684922,102284235067,297423793991242605182685502,309521760167592166357209407,2476152119350389037211321176384,2436538037502888989452999004481,308311653576219430940381507,28042366043830084112709,229723062631056051436032326,83086161844304760700203810415336296777,478750269027835068952154442,484784271504135513069195596,102285480270,267200943162201960253231441,2535609512110016986025940717909,308304126367774272855937367,162185370026511246986551563982979010904,113022505305,2535609513438380717716632736090,37783417958417406103900,3783299521305122794240196153693,8600633083084024076584563507335522,308303240906006947791933799,2198802769024149202000746844520,2466236504464184582819367489898,170161387127468202615645079795671437678,470287788290532664729211248,20771653705709708188292620749050228,1938474340153056681989179226570437772317046,470277161668759962972721527,67797605706495997883648211980384342395,301058836672367999631790460,309522645683378482124132733,301055294375075096216506752,309522645683402684265075075,20771653687573164220604610439745925,302266581756288517379789190,309521760167618551144026503,105505788296,3723877189608053071708579172746,309521760077484981921517964,309521760077451992008266125,170161387157184808187556202357419348370,461828407236833154376339859,3535697001172510454354219766166,3763492480381354750471275680151,111948763544,28883300220580992939598538756723097,301056475002715806500065691,309522645665370692764242334,10304702166201142054406405964435874,25475914766627096899847914416869795,3050424501049752422387882791332,37783526058004213338534,102286004648,111950074281,4129922732009881355041239863722,102284038571,3773381483992414502928971338156,3525801946881099906468214346158,82956292527,3525797111177821447951515521456,5397352080218443683328783474561547331010957745,4169529558678970041954773569971,83493556660,3723878399419406515654096589238,10385831768338971542009828030419384,1881880445346907620353327534521,2079960525695456527984223687099,2109671086638305654581802668476,2535609513290608606741472973249,297430878405763610013012418,3050428136091370625695795515843,2466237713242430244858865783236,2535592586705838537843216519621,2535609513438380695724521132487,2466273982050450724810612576713,308303240906033336071000522,114094805451,3733752895034952956849879781837,2535609513438380711117683921358,3733781919733707583244231184848,309521760131528172617109970,3763492480381408740881655828947,302266581756288516842918356,309522645611314291016176085,3525793483219698919142050632150,2476152119350389026202514788823,25151356598886822673028004585443800,74901983706,301058836456188620449812956,24989077542822864908519858592584157,70456386216624323759461067773664432609,30506011840789780536712606355067362,309521760131547963826409955,372358007887384040822149605,115170382310,461828554846790351815905768,59818018515166774244110451217749119468,30992789678531565930422283925426669,3783298311641415349487571767790,1938453072505124126963317885601132298506736,30506011840789780536677421177147890,2436528362258832773967503987188,479948568225676996370371062,70452816175774495827795735522111001081,479958604479581744309408251,70457359891139638563532955323616924158,115168023039]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2932143034006621962718260735949895921128612368057810814536102567976783556046695889103882174529540946721121569569802499191911784996995696195473903164789826758251016031829787909612142991779127206090839341473101429230898204853200823275243570044915123271590637306709651196286440314676643813320520626302708800552362687347499458758590293362094067590022099316888725787714843441446300218955581714928469908597229208669072305323460118616748182847029561255814049268477458493758058334198793078342345704828448130328099690922774461627890403977888912678216847207802487816775051877926729390983825864282143587115838640523897910184926577094641368948937920881566589184056070288507195447616966990295214817215946843207810257378195805877009864980245726193878672618639929488889844656095839553229443676741318036354611087225801166048738033527392801228571789410048548715121192297532772353336913830013485433920004594595256948462724045380771861162197309759765506784667656319419148863217966637300926338084662129566705757124787667560565905292156528236591817876455201261482150858727333532609203603811034779803385926569463367967802930156266211653816959137743853866123997045886657649111875058966273990880332601196149323748407740510478023494625451360012009690484725828010505023867960758699210857344443707659943876740927524188056093942340666801546250744447376329349510020253475360524722582939338102699438110486052625414834789647773700938872031638842813975327884655583260501498471063778495923189261896740924567944173975416330979505962067383520239416104403923993747858276512574025479999503186883757672219288465384801060224795191793075693630599821548694518295820381263882849730668668176013465568013316743055613145652256390600797729833831705904091983654385962268639073800294810853281375071189106914251118344412561653624564407234520814175057589528713912898236742114650793058693061110475477500386503800180060955607860099748756759073578736718837938806835595609013793117675010619180212068853713694612949775124028016209777671085480360283995782676034142904273476188635223901478851398376535187293167849222285354657621493427229989339995335133144720658413722436388151074283773400583381473313237887809061331100235476477749713305451619236388878074081134786689456515344914650713370379591615703985983804377766780081735105854386661592505333061394234780576313780246482422690779912963930258829420333304449771168718504269692223277665259961191969953541254583730366469670251173934911852319680561484440659693272692382725222863049831496172090216952684797440541259061159073821840284339136610639293330221351148582354517948727649384206907936079208866082641112251456431398298907722600304922757634056963396906135244681899995724228766137994272533133979229650730964875478451300528340847060474589216837280517004185748565592462130990134902971350828137882400971269368107492656180927770067728963215115669850599031482884316604283068304364462492297171514075694069317133953768245748990451940513562888785780104779593170963131100092742424908274203053708710552556936351116533580181743380832909905589552158938701059123752196688063253331092074198465697983707664649950148498634928092088220544952617968299581396801503189103225955573000978178588462392438720483979174543155800620055926594465326633441369253452536245936662125219615254428806348519147454108992167293687206364874161841718552100229211521256575521381888552232679137002337495304523059068069379544301148974905465351933893259216361319262442859602911762651239901815384732403985552735514415611917080085082540661225286446001017700052626902562134286024542044928127893041585672977973761589164795004837747696187659358753947112527168702776509216158618668111392692900896794324913435177178987744132831621370052374972166213126747346869917236821724011604091813684139977375219499397481505640237415087431182940299137613617835941357856706631852779582713740558602265165467456025009454298677604832312315314787537661319071191525015449604727720778915669203311990757558493638782807279098122613578494141127989456928370148290671246850525917944053116848487219600166665839965421593026477106716781918370640202103330693989754053872803430270789940032828618678329397811372381536114597243583711200140027091734248627152428465500070525445931963793533628972612174190206571004889571907874156351682488670751019294210868955018953823608571843095234761932467201610906326556982862043749756656186469609704219797205155265484393004411125762)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [84566118912,116242682371,3080135061992547499192057729540,3773381483992360453135567294981,3060338910847023991884305273350,1938453072505124126963317885607733932200455,30506011848043778176258150432543243,461828407164757958756635152,301058836672297609680687633,22717170333583424789525594194350611,3783299521304960605267365433877,114097164822,29856974740725743986936139279012376,3733780710070000138491606798873,3723877189608053071699988222497,3723878398533908723922275439139,3723878398533908688737902826021,116242879014,3763492480676610742045980365355,28558900509164714133691705498047021,2436495720376259463445486866990,115169989167,3773381488715303467134850044465,84567298611,379621450313938518376616500,696981374102783336583550534367036677165621,85080734083956028483959120700346536505,28883270503974387380156560709915196,3783299521305122734857977958973,2060125676673734074760981287486,162184964378319173067663356096038965823,3763492480381408776077034000960,658865758646026166106214382461635667300931,114094019140,113020539461,2931607651213767676365062214214,109799772743,4169536812676645655884194386505,24015403004543193405155310282773066,3723878399419406482655862362699,25151356598887265412911167240442444,5397335743342004957008384139956039195459457614,555403968366081736408375889303282139664975,337295321511150753755042384,163514598081719703039442622885966910035,34831632655246777520725,3050424501049698372594478256727,111949288024,3624823851101936661010415194713,19229903307243438914797794228834906,252695751842387430690394716,3723878399124258614864468775524,361484464525216039005655655,70456386216624325530816945786311742056,9317956058027188911068416241286539404453251273538647954028,32470161148251430589038,2228553225847625515833628430960,454574999821002989960434291,3783299521304906568672933286516,696981374102783361978372380764608531010166,114096771705,2436495720376259463439580762746,28337117550869238256252,302267467254038449236808318,295011108088938300936131199,36601258895891119215233,23909718829193849737859,4540129834176254597,32321614270791040504455,3783299521305050712447506158216,37191554706249824998026,3773395996563116707419159270027,32026394321216353145485,470287197922664710911758991,459410703171527897864082065,295010370147117757173961362,30506011840789780536690616122512019,3773396000105323967916474634902,2466254643221995685269370573463,2515763782460643948986347033241,2515764992124333326563903804058,2515764992124405384157941731995,2515784337298990690040006316700,2515783127635229254868411617949,2377133843235266664079709704862,301058983453634264909746847,278084522940520851268702880,2377115705658155273135950140065,2218658173032152683010557219490,2387030109256474025168583266979,2466258271770738362762127217316,170161387157173928150219507070226404005,2218641246004390540363750707878,2278072040624667082946726859431,170161387008599359229157632466894197416,1393962083348219515827364241484561250259625,170161387157173929478240947597052220074,2466254643222374073399976661676,3763492480381408751883483222702,2228553225847157128276899795631,32470161148238543098544,32174472690159508329137,34535655966782998516402,33945143970446965805747,29517817271173190390452,31583672463447323906741,29517817253581004346038,36159672105764133966521,360275537912893099765469882,340930363327552033328272059,442485446296811935570006716,442483380261475680100225725,336094070185619924984599230,336094070185633119124132543,324003336069812544786797248,355439244482743809409618625,423142632912737698656752322,423138205676134613663027907,406215605402765844656952004,374785746963422407639732933,19554540751508868847492566442054353,1257898213499503969488221246162,1267801729533547841065361478355,3763491271455336935668464653012,3723878398533908715125376586453,30911660032861337989466484223644374,35049271596843900279592537636475607,236630168396478300677392952305434890968,696981374102595161235098419262847787504345,493256788495342665231176410,493257378863210619048628955,493257379079431785848836828,4278468282136083506145896501981,4090253029095270880087980479199,4090272371908672979719595070177,4090301392622498481251604566755,4090301396164705704361229619941,4209143638755366494641562391271,115168219880,4248735956100614165207198208746,4248757717651027156438692467436,4129915477421837873158001595118,113023029999,105504215792,105504936689,105506575090,105507099379,475112864947218479671546613,475123491568991181428036343,106578023160,106578547449,106580185850,479959195063670864927068924,484794898125908214825685758,489630601404366731524510464,109799379713,109799576322,109798986499,282920816586847326348251908,282920816586847324200768261,282920816586847320442671878,282920816586847328495735559,282920816586847322590155528,282920816586847323127026441,282920816586847330643219210,2317687329479453304041910506251,2317699420803901034147696612108,2515777080644479565913584046861,2456355958758781312716815471374,34536232493511633539855,2317687329479453290847770776336,30255578934535570723601,34682797512225863111442,4863988760683451157,28337333750042583896856,28337333719256258319131,36602663928806581244700,20284796639806441709977091107197728,454574852247070182097589026,423138205676125801732084515,295012731564541987458781988,19797969280834683930549271726265125,295012731618624756815860519,285340734711818994744169256,302264220284781501363098409,3819512132756706093,2416735833167861145145346495278,2525695107773648276458404778803,3733781919733761615448401384244,162184964378319168934655794120283394872,308312981777792936201655097,3763492480381300689674971222842,249913038346299138246847887147439756093,19797810808792143628950065310077758,155537688445777277531608459808732091200,295011698492852656843920194,460619628919076135833965379,696981374102832883205835612903788915725126,696982703330828670541330989334585740628807,302267467019816075650634569,2129510768264001333967905723210,308313128739189992433128268,3733781919438559667073521161037,455783778066684812883104590,11151717557364347468139342801340338598374806352,2466254644403037751711425893202,411048357058066173695497044,504135645168392620147872597,19797929666752836502499743209001816,2535592586705838537851002164057,85080734133484513781951772922247156583,85080734133502651064185549435918652322,2387033735443474937917381448613,170161873954818711302031084893849523125,315975245139011349859798529134933766256613735246652939608016262111,28272761645325167835250272946290712529059148202744397878456337502546727919,3723869935315049452601081598960,2069153403604909313644324564816465576989681,4169522296563736190896691090418,279811905220486822755186768686405522420,3451287890364642635205205523080932469484301479905151574625508373337080,696978715322273223973710376501422668944378,443691420259010822885676027,102285612028,1743228743095269751715900167165,24015403004543045831202720606360574,5665069925588488346127799909648028520313820159]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16557616379650722277189945541465281901733475899893679383509529465781560366340451554038305127602557027673744119324944802691723189063570547711607664710199916655611995477785572895235023024089873227624787111753611619688966654629124666297667863015909384970389994215578151962099968556992242787714928838943814592748515301259542698701176223192454469038095601383414872544307926116970241875166224570184049338672162048879869893514836751893368518004228532193201324827098733200143967959594587824752532708721445557580456131591589361271400553605436585867029862704739734693857709691930169135588876654558382006629293419081722618752708678772715507212479145486316306431672253298099511609810275019032867931435305403608073122586223462759788528236512819407041406749709361127208448597045736085645838464488362184499801098363142848699132942729831877511174643040519507967918754507687822549986672525208487178994602729287343337896920727964430318387459090653262292966143228432772116916224868112954335500363898273209148706237657752060006891963464820194697114334489662580674808694177885720749076920146613271272070912554211180238865122905633629437848974842540879092345837425981275223092631476514767419622733948462940799471987226808004443818248136484999905666866864686295733319753313021713156827644181570777808010863778718940352092879367174133939248235805435884430440681834950446227889390026394128303269162707831111863925426926821076550555460019316866350058705814881061744032771939351065255726101984743676623767916462006209698684406018098398257945810878701814412017302499955192187645487639050954327813679123900384945502327585683167129831567910128280358100451094833863224709871850362396560647365784218872846463105971877363097201538311041801310334542401338591503294733232810571777550250918762171708979868037700650606058292414036076098430632282369202186854075364457355219459628058435307723746842366897298441967797452145829451643150391437967861914880454427008033129442214790343720296784594754583805857065876416990970011820284897252180872119639644815959960169315512236257088304314446764399967720679636188189470642736040635911805896349051579837290128307786963481876456569137589981858410940820222209959947313778346144190265089831557895940536334281604941525467126006310486595432400369372163577095437518274924952870857181247654046796702853140433011099644791421468831167383448480543205516426616610225356937844697855211815108928094384906967408531538708066671571744086458484337475717960938912016984020567122177767085986734492505720446196106850126090296331704896968258743040476017760011509926281882185186151183003778633599932937759725741434518584730385049791123307657281821328181178538842527867559549340627563168015751417844498091784305855572139854736759350787882275278640722835392647875122473478226547149747839142838780501981108622094276879864766624066608134218145596591692975911528416447073752226564446847887878222095305630426327280874777851837411207118165899426936323006520443228058539757366818679563531417140774195353369439797087635985588108393010802324981964982468484102811885725548545771156740347021860591889314113697852672369188952200653878190495339222109382273133813364529017077289810238785930264120885260546630024600574959695296520206542968769781365600321054127183205194582220530527259323529701051345165357736941406258888135519620413277471380878934479966707183666580565584097188834632949733558023373921220607278688829404550507829233321297413560435502682355217157311708288987027768413358905337895175536030148636100970876411511460170333621382506465765187626001303644965155349138138389357419216327132951617516836491217248581335265730231121273965116283742959734823665307832876890537669029035830499647113479411532488273142263473273211146499419527837938855517414011518594845870)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [84416120135610192093977317069605344257,85080409446555289696897444730961663015,3723878398533656513547049145384,277153449228916991009379161167478527018,1938394594587313354953528472171928752362539,2416745504574418062178744144948,77831563905430719480449824596855048864452083586109,2228558059927122110506181628995,149555999947939316852673900377228710980,3842681951956134581177951196229,5709682307679990462751960078178052320597382245,2387020434898185801986774013060,29856974723800044570495395517994117,4159633292952730481638818845830,244588337076039802588686110220977738887,2436545287220307378776486646920,2387020430027524740010880668809,279289906678997778231399563,3119749143249679667988829705370,3451287890364642635197897881057123041053968032488930034659774680044708,82955768997,339717010757789053105083558,10304672454427731070294098092790951,1257893376615039338133994116264,3060328028448395935792596391082,33650626648388334130347,3109858921414632362678089487532,19148892559436573398894741836928179,5068891270403188715524427851700135228722822491904569194413055668425920,317309547632615659758158690172641915485339541842367685,276877515906575464906364102,3050424501049698372588841571531,41966770107368231200014588402115310596981652214605412372314110486166836447,470287197976725500236961005,4282227697371994104678583400641466611057956090,5397335738024849575049956514012681388129654011,3451292826878191990204617035566592185810824899076530753963066635851012,22392978635996709780170508754621702,11419293828651806548417129013883211904421205263,46050177268085917545687240155212288596409229685155225269125714528365122838,4040787420632753455921579234602,13357271629287015020119456837185521040175604902266097099575390257244418722962382755200,2287986436843855914930518726017,207183581386732750794022355136613079196222449056587585408418593191999516251554,5040523812854111893538100881640523157217613219,2287984024895895413576502875556,9219876341950002712538610774481967670696676635023635518912,70000534736141177856984782455435834972802978648365629839507216392052463101601313480146172523345581552,2228552013379490587304383485425,2416730997464618722024078579186,9612937585880030404177053209725538007038655396531092526585,696981374102832868696954727912599461729786,295010370147122172668810747,5284570843740393833871532211929898665130996680181378798266462261941759]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1148419010880972981684513084075546675791667428973413005157612904949327197090992956121129394766507289611876496248420961094802423881106430951740453347952553398940642906367608463190604153492318140978134278636457678797282282428554876909354087220470828645522646707779870984984195497679672667564433102310711827311276364001650842317334159491350395950743735240931675021068216459894943090645865770592918913689077417659039502882439436650872978053390582747246312124488047695165626571721591187514732269239076491799828387941204255731498816200354806314268218611131936482535017346663587536307247402573537421755766984049493573084654009694426683445940942375084887717259113656313957502893874170022181517354070231825743178659831314787711441738020720032565581942778977249535620724125469189936409783782387149861268121942816558271676483148109657749670090306801823334894328336328268443941285327217948794644830990547434706954813449520139968434528935710343285217557696996678860130056977975559491064980288431661302726758665431747503345645784544062584123067948158861903879975132482719031626802206928881263810618115648827909644898026271595487983834472262369943714251571859096184376999802821805224510948474088645660821769638198854705230035697430695710596152403623429858739688515866550482317106666909386313284073951904173095846609296657381169009149966308002115971777809586722792267321370985109846669486442539656092550508970653126638103132971449173442115785173988092214614218544424947979054600681848058996733881653025025535874938185239637063892943263789262270019974348790232595836311495743522167471771007586720434288546644572330710608700003521985409352346090368906441187858597526889855552492746205142899613311692289859236600594929045817127991778325207398507387946416153741513270629337706083467441695663123719426099361466662214326047404946841779938857059604849224924543930975555253816136732772013228891318932728066548647123762193843741523549382073768729604470104572441270887084454277135562748500464704611149127205456973199572557315823630879990884500911845879258740929267736634600084999540448105654836666562001098919012277912530255932197391068693893789134763206753690797598208231726195531570630626448599301288189591767639520622023870088683437026604619991649069848011944194242902761771318716241707325633563774070016216437915311244855637956702790973493042218983212440766653833505645876986563521661279351192093261781228115638579162994929686895737349895613044674688675350262516658993271508778185165510132126167963148363160629394490135824262509815423804438475497201117421830931167254466562055455132143444413760130489487807601628020193240349145604385388238814126937202739527050432434573854240786261533017525709964669824614010702513920122251532013052101616691754846515504785430394178179220681057025136813598549409736467312868610810557785259812927301360809727453272520314351355326678843027420764650134649440227116880277437423626343816889652514709762640060576973614477128271493830026085400593052)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [309522645611320897482626797,2786704902012108492067836044386153901584451951575684063389830390520923783623218934,19148783572349589472217744056162091,5069075544815488546660674383044441702711709098806769410639150473942838,658856453806637001160085835856969646348087,1393966070788748639149082444570554322130767,1897365582024313066575164993291350985104928537154473802167327560436698590621964197,4107742508908418982,18662045389796671580519756151658407,86238945400686715514073671401387630593175581628331,295011108088942715088803758,2535609513438380746313332135855,2228552016921805903403476981681,85080896432399607344587011642351163315,2218658173031756291474678880180,45677323562231731524274072920384882694458347558837,22068380863841420033864592078935990,345601694843304233347258524786789875762343050399894191335121240141779643340735,309522645467177120492656576,37045314008291889780674,374188634621758769891206512661565666526988418169378778,2535609511667114962279704860640,28337495925805704812514,5397357526731373475494443725714463767805499363,291386101481450518387628005,291386101679666081696847847,15701118585837321164321657661906027670506837993,295012731672674566862411754,2337443590648406740186888837099,10750244244124115682906406539802417432149104624,766340952135603198921403084082957367446972451862353913,11240773501612218706010086268476411836876625915,11419370057219314559109664856643781076967233534,1393966071437874882987862177106100377098239]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 13057868443424373088195517739386489259377395410656533658186424757294912038466247109712432478986008495684019822463754343284598755621193938343975192598356666652699851294008992516570176893410194597991783272933982990260824550564635658058665382352283224023312545940035490327762678785555569504843629950136498644335177278068677440789655627084597092201680509882614175109083241314289920678738626319850203375845305179079806545435543280397478190033643391570923572145229902112828980173593391298821685619150406672031503792050835931807309889765996772414957960254553235175537070942519876777279829220714110296077635239359922236211584757684194582780007418696319885030548338606432112615062377260453996007187866731979751595836633293394988011815845525030960990098833176437304786342310969906788676742116696798314646282059720102220079717432839760969382043363116307912400082823568714870852016875511834074899735194386558728722689124473513102802045540931373465273285239947016267284720653689828343955548427966184129616270848933506424466466649451073839309124524614411183054195789939025971707069649383555470676187078154849451555223987531770574648569021679542871874334509736139568392628518733570276312921783826062870292465140706542019985479176700232471450902116108769770423055532650491676265232918052941013068419960657872075505569122425359413679445746186009074106702122613367638801151551998205774456415897947148047228639860485350374495839817818187185889944924431047830114852081139292042532515434642953807136088493080888072255563806108204724715847567713301000412424496860316944272599443745029521107774726651730567883718345215283412595791960274446825024466158040770682701658217394876751060688012313253980786562065690631998602657715066528650981236478769133876480044421732024369704033612900734248211459973791001291672527757767622709665676439691200671959134305933135387653345091848866990767256250553435561899540508029420716413692684085556763023231678915139386260276295937003654673913997303519420177581357828135029832083134515776959960221041360783009741535957117720920233243055049069869185286160847279608650389510485113985173873391371529075559954641074858477947758045295278408139865158005267812376272356090093664815891435379308660536018657983690527982749708422356199508043994570582123408049593167375196032734149690945998774972119990148395703786975433625325517673904318624622585791207372777067749754330349617029915291994829400974481176942488866647652809507037069081390770091210801240965488985292244781423693759599904050759308009491590171647830074090684232923517736225423711406677309016205101545851872062182492395239758677177760709867797139180022355735682444647018811013536388920797815964742813480685394567865790770720866323542218177258144339352849487608177790746378658783155807993986557225323168581029458727089576886925047824031795264326988807016037666246950939289798433757140094308)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2337507670653596706381431478273,8564292029961362202115707770666137784463693873,25714123113271518472005205309749356077960413611592620005726274,11419370051901996838606348146958189141950470224,295010370201160965587343445,1897365582024313066575767668653653394073863019234540308891348053023932574805760511]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 477665461366769414165824850878832245482572566937782585270857681333965600036840878777010811622049358742734949199014655246090860156497645517390159170160422309616961139036031791962600569935376207492422984363487436172542448429511829944269039572476552103502599654546244417504254899845850605002681637255414305479905664285556392705470912398899592727555331757691889162020480065276881946845948837320752571664490054594273447890684633012065108203323842688783323244798853141225149246100668964868607468019503761148839746573446292772440304042691796233866682902579272487444743717446683873496646711018092056141894042089932304765353503609846139546750965854185199345788043996562731042394307464756349815240241426524696538894256356808153210818316469922469743826210669656684291947294040348061049795719622255044947957851272540754707244131874338613444063825995143127122870176954926454651886582541346400591391948327319636608928543994532818350357892506079889401605337720500327276102223030320993382570159181037736840051849587182186417915861812985352752326959133053695470648800902731172420181535932526015423807641475951055290567058028812513233482159432567297078776915006023926800759999406792867580711318296483936851158741961454442724559063779798357870127528937570250423366010120910620819022527705590192297038419147780388616539229841520145254784922527545034842612057925587130341741882310704686892423161593284245958142330377700515537146906007262949915916723801488248558879887463265230855093979979229126717964139267722010486016457661813183670559903052387908438756462043362207161304013784861547726622385979559910100776337777827437970589970867005521512018220755357638622178679260764273562823468896612339288488015223244570568281534237362237560271592931813383976174772430758852971408232339477190939909298684363133137381090049494091290802065322411749531761147530400910923440248200621419470814809269066974865794413763505199874781040300112668202320483220485479460678990257648484210019549417282008595514737387283032811364416540200383147185601849627589819455439130462729852898825303385872411136668993127738274812246218240576675613163738548343586268085488864375641653688290115480037935339804569705505427957051435524697057869565542031499243113793656127302125968428765971157670363007486954932965665607096357376918684818270425207792787105197991545116228883211740689026817838066705123249882296009069957807971412077578696722554038787624906097012638831258512584339461683811778755337707105802919789808440758069032293763805327478967583613095872769222853407311750769273604673176357692859657520649672093212489196647777063691920841263004108846877648089009312777909693221084766692190211493669937877561772184530237406570646157625050697786152573549624053146650042887853235671743007525432253493568471161054923845979491615394966)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1328615238961551985241418645183443440245261,297428516934256610371115535,2297893588806168727225953851920,286549217611371284277500434,309522645467177110828194324,1388516896887678726222996641882120607734296,299849025210844260129282585,20365995605281247586097345128962589,1350403942564537833399225782042702287706654,276876482852898336196401695,2931643923859161259422145354272,164178806342241250217923298087833442850,164844069486232948137899918192171686436,144902403888464179111295630985744357926,36455018197933184129576,20122378881261805460403184486062634,298634195694498312483772980,34831632655242214119990,76332696027358731559641257202510552594109107528916596548770359,35126023839124121131580,297428959638095568348846655,24989077512599129068293971209984577,2535573241531235197771433548354,309518217906306051203832388,85080409585228759254296400410623384137,295010370201167567220513354,625317445856122726377570487789859473246686134416380476117007604350,516713542176878468666013457419403722997683510306693115406431951554,295010370129103360006691594,276876482834883922386098955,696981374102832883206426034821534257519554,696981374102832883207163850541287111138244,1897365582024906190339561330028121128529795575201952306890557907792640837013511123,286549217611371255017380820,3424303249877794795266386143036230453406596786576334970840658401762287,3451292826476580114701367103303606169238629834238365590078590691875839]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3204231487940099694930211879781449976608986454640364296088891109766925150085012912379407291251336695728334585470672235389343396010174273006164031665156743984245366041766603612703072060980734838312619217861960248489070062988903480063611899829773746844928175515880819282368232153341837615383229558967909136347738025044544620471128144807334475441535156529335246601175375447931560006223266328193131634396588106808719843130455564834446221277877193759915439002980467240786454822823342861402311273352630124807608570604709173638093897599371974696406777354109780949697446952172695773995908285225162638401514657259286575901909523555838018304613609080162483767103676427086926741121110526251187105429456329182827970546280537432501965115524379464103678452631364653456069766818495770460290799866785347979742070060506789651780825937803192722521012507950833562382947915353739188951566815241662062129451713965740137356594859030002240468104927720942866388439939446128681437286365474286361140714173663065008730632983612683507622849862151206539304068545569633620380738184725776986372287253793241035220107549122877738379355861921005318544575608754100424622469180985786514925643307205919576051166784420116598099347044803651272325494857718260356845273745830903422534110698689757949831514916449052287359727522154202621565024235528477886750832481719257962001524446498526551411029234298517188195614761633161374836059612764775113961478772123500718795215614672322571512499563793115921066541664857992886365919762920268364504196553641374525494460512817527886021038394978217184072914698271057641079614018263569274950450625700020060891979715705737897985513062333715087324185732222738417333593872270881868991978108342050610308818437121904651446004465390349642459009658674671303859315301554637294345350746312282005309331779135193673556034029968834412164798229777589443540500202487908411565321576970207224976961912449472747546256391905607378364481342281224145116292484069866535241365131129807422090533799097882577690532500738608385520845972464404989041897088349285854144789197464055983898008194740306547179532028970360501534998776338103996371533992883804242334302453489620320080306734606987350221240710340772606640310495924632988150692604213854545565907251168961942504117582527997605600673444104193314913029272705930044401557499697799406151439139707802398382033321988627396922148522512480959386525530289221384131740867471972752932597692673375776087864205740855577562282827242232999175386167190703137807867501753039997509277775980053231707153605020316001692451652139952609062362931317476347547885736788533685549596961809316118079299046398040596706666850916831395649274117965469752132744740869612925342668187716139436105092146880142250128130487804960607336673612080128242569509032329292508832498275586323817138153329039629275955671389239714261139174541463778341425804252243544732018964269434088025263842805394)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3109856503562993133419739552785,2337443590648406740186889231402,1285060426603059688532029074533869735124013,2317695794469416249623635303471,85080734133492979066594167933251492926,58490900147502390790198005455315541056,3060342538067312797528396536897,259947093583189105867267139,2476177510334664067738701995076,276876482852898333780483141,309518217906306064357268552,3050424501049752422387882269770,10437973914334677282086848836884033553762884687,1611747450475625213286473300916752916552787,309522645467199112336874580,297428516916237797708995669,35421784130496021437528,301058541308287839143500892,34093618750726335110241,170161387157184804940532860442506173542,461828407020607583086943335,2218658173032098639815028776040,4050661917871631396599383661674,3050424501049698372587767831659,24989077562165678022353925388409964,309521760167550372834745454,3423140386208717936,37193104124837518548084,2466267943767591090154230520951,261155133526676654541413498,493260478438632557954407549,32617663014660034665598,20203587762346331389646915388841087,309520579431856254428028033,3525804365175551058874964515972,2377133843235320707275238153353,36602664199287515421835,232136189759849295519194252,232139437269527187453942925,295010812923025336249752718,309521760167618555438472336,2337507670653596803153755774097,3050435381382074904257051630738,291376655703572692219436182,1901671769201714720458137410715,44214974365898902536844484252674918008472383724701,2535609513438380704522493205662,2387032521352044518912463150239,2416735833167915194939288624289,44214974365894249751705042562472903095274088570020,1355848464654430051048671629087049395477670,3050387024349290319090063023271,309521760131563356989201578,36306507388855183973548,297428369414349415783275694,309521760131563365848554671,2436557382677474330519436205232,10304612959555172107361790160673969,3819512132757789874,165508440085283669840027175273118047411,2535592584787088910602568506550,155537363828188415961799053077890735288,2466271568626570575564973415611,2228552016921805903403476589761,2337443590648406740186889231554,1252388663997044768903163283301146961124548,74445774203715786664649797383481400523,24014927624686742370886763183381709,33797732162838648167634,3723878398533872664338930375896,67797524626382444011397843746247810266,20609315192253433193377055350201564,459410703171492704633396446,24015373314535170207209913720806625,745385576194940383406040508245691264496581225601834211,3723878398533818623342425709798,34387757689040325975275,307100807313237028031864044,33832128924828120125821589575048433,2535602256193681843239114415348,2317695794468947829082900405499,4090301392622498481252409875708,5575845161403293275908102450942037030537993495,2931567749578026543114636860697,20284826335851861729320266833141018,85080734083975374691255843334925360411,22717170333583424771511195684871453,27585225980556892053241351174397215,3882326258719940343936451812641,30698553024673011178787,232141061844209301687639332,304682366567314857698270502,290177470341320526220238119,3060255481682175350000681491752,304685908918776304995671339,307104350277216629134728493,307104351286161486278303022,232137076789023220387847473,51652612997558112591157,37783417916627104865590,35569556421802632584503,1901671767873459075158502284600,19960278086147424687383575307230521,442483380261466868974722362,291384330359841057743478075,276876482798848542256012604,20041358196074371364461795717684541,272040630973543352835120446,309522645521233511772429631,459410703171527889005485378,301055737187024657055358275,243019918301084286475345225,454574999820965605759786314,411053227052551430178741581,3525789856442185959491767672142,3050430545678850488933465333071,4209143639198070324804252409168,2525696320241621097392370752849,1109328479248702872074074791250,4090276000014495575089557380435,155537931874327154347719162468929379668,165508034338067274143738734399155346773,3050424504739029172934121659734,4090256657200985375872209493337,8600633083084024112648552952438106,10304702164989264179202262459260251,29856964834787577992600490628914524,10304702164991478743359784409111901,10385792185696870026159227760057694,3451287888354842046420831445389438282328996077602606648045526010076511,1393956766192807864975043926454439767973216,10304702164991035931339861804752225,10385792185695836269885367168310627,25070296340730316931745904729922916,83086648750910034172654521025814076773,85080734143412215417198796830121139558,169496691514600756586147933799960255847,252582202588486279082914496237014228328,59819560017913150879960194246011723115,28272761586082383677690046947294104371094379886620116804557802222742969708,1137445807864647083870656279453923267145172274601893229,1248192555934793988723529972610682611881254232887860590,2476152119350389041610709867887,696982703573979861394791368157268372233590,2416744297419774144188359548279,10884048715314325628384766451984207245547150715,2337514925536680037839022497150,2535602256193645803446979042687,308312981777799533271424384,1393962082455684564216411073679616213261697,2268180609716298340578940165510,29517817271176411782536,766338759660112508050375706243797640462787194168286602,11419337386787721877345768135592088859356175756,272038565226472660842093965,29517817299764519411086,170161711725256064938674854594491719055,309521759915322405422931344,430393531643407235837730194,19797890041790804217986280237178261,4169562199379942833079845461398,274453169950472785764130200,2169103086495161171402416987546,31288920899224704032157,2525695107773648283055474548127,2535609513438380704520614157728,299849025319003227543575969,308308849382854663074553250,2535573241530982873046192790947,309522645611292308568743332,165508034357877941549763662685065452965,85080409416844729344488270072202436008,142243623378374542994087395796564581803,17201464286141474253042658635292076,37272306354354142867972021413906551431710042627502,631635859755516942799583328910709858901423,2386996251363792715008245800368,299841940201654579430596017,232139437827973541247884723,290175847027696876595223989,275666374063410497268653494,275668145167014355499392439,308312981777786339131891128,291385954105731089848114619,2535609513290770771524779253181,2535592584787088904016773520830,170161387157173929478655296354956352960,28558900489821458297997686758448577,494463942418609938515959234,3050356800613450073411470663108,3050424501049698372592063323590,1393966071762502398335942136902668232170957,85080734143383198392956350007671037390,279811905220486822755186775288039218640,4129870738606141918802099346897,3842681952546502449131768651218,94229994963,2109671086638305661178872438228,11106952696867503871949628686079135660491414998,11106816582590939504150934732870630285139516888,309521760167611957567561178,3723878398533368230394339827163,3763492480380958365525756190172,4278471909355921905637561998814,302264220266753909519621599,2535602259293131190792571592160,1257898213499792219662293147106,1339506268869355976484090651544859076206051,388114463072884636310192516892902544820921236988544128011522692276816089128432,1393962083753946954199307965732154125590003,2525699946428766116524559080949,2347411190672353560825658613238,291384329783294536016403961,8563954436618376301135137823358614712854126075,461828554846766162560097789,164844150140446770134434710692234763775]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 28065742602783517927072846589548579027079370378951687098493466526745240376539448113003651020543563334046580037860090858240692589915615744386236630097664885960948817831740921883414592681155421229335085443099944306342869146388704531254568125685817274858374693232624349724442091217419651804735883191379228398781255548800344010067434604464450654465350582193554989760741460845840792667646022390154921611866924792241088830807464451909667911545596374374866966640759485653721219485208500656966092340531147610254456849579931683015739175295094809567963531288756494671771795616280586423398529478276387257906966800668381100305250787563820643559365945899015924500400917616226495968400760427273437599478254163530807963626119381476948138170324119941629411669740868889647559972969667530786863476449666610017000589434744397068504701163341810666393751762279380654130765496308405249706745780568571518208317404015217337241537950508581588814648455987413727768660058966856718518900598343629368263686824352833245289264320996731232002815444578766409747858275537683375759769946632561343660341696540139166052681135074053205448015382253520504708462493566462529355163027528459688672990334642218179717074998922903767944701886316238036543013422023125124091195536288048918309761235674504113876639895525243511563528879535562026336308503703463186248215345007315783476096964833797066767357432954712761216256976637686501721308714540907470640026716200193874159119429058212621334275450787051316170882031365666158909440832567019209114166650533819059791639019131618321070746255407340261898502870208511193396819188254065384018455058925962214167460445560873184202058526106372023554149989037437925135484993165079422182088162820281189493698388748291830172841951520651972786465296899202790326641631825133855456911082541879934127745783671560169367651701244302950129358128316133934791891180123520397043422904407592686208731443339906075561579847933181863198299701226934345813589797844835995286613661420239963143748587958083659379980838088213616468211526075403995993035540484956790074261599957199533481413538559096082989750100913878767080356696868283385989669574834138435884433633384978099596656002832412593882719267196776944612117466793489693948336549869499848995459896449106414670220232385071820371466381887562180841632528514065116132394572792300776239893587860168899248285913528501272546630617349396284684263986682206683755801884765835537841171451083229864910046978356472016281697926771339692199184757889401048735929411640392714836748989005434634135942316072150428013695885526211335746638460898908305047523496727659368782280888172191416153215504098025787718250090655887802672366450243564314411034859364933172215802178897174084267896679114566916009785912456435712099928325825246278077981235581648053215415347758275664369640248954260597437572363702891224170409131952999302025658110218500743365017102704188347819843459165286548027993461759096735900902131249579366217163309179709895719301223599763538079229294996410930489646418639896393992613661600171841861880298359205039676765856563769352830815134148728107754970530384360827105230864483555777242567678107969890301453573581321799168786139740824867727647374605794851702040387618796020270043076060956410197478063378762951407362832529441905693520945141133059542217493459289688236741330304494053662914601453906730993551380019090287245405806621848002461816874533009967203278157945745273113471658791245844080251785303546841335975446868393718224803033419309955931419803549191054435697538587404578587277185859817501559236624066493390913305963124709594748274947761377682782337969680517410378742044631370844101029704371779691780583392538963972304199513144974238189191852405102194365647100273831916460886297300392477147444311441856194002438823797165463162535185237766328344105976909627977820865047132790529004222933361838233698690864982676939476264)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2693850619857224027070871641603,1393962083753917244847881826523287425916420,309521759915375181712629254,3050406367162404153156858846727,1274162084155882105240041043742078354071053,301050571432061099081244174,1355812570549071329741503637531088050462223,301049538324314381729177104,3050406367162458202950262365714,29856974723799454220641849069542932,3723878398533872686337485446678,1045417885457652033969117699810419135356441,89162127075855619837187561506078106772426585021983,3109815400085126236027799543330,285341177433676756256202275,165508034338052766886329406259382459941,24015403058946036005546125238115879,1812555803146926324958976581160,3783299521305122741461758975532,149554783003363098046857593660636438063,2466271568626570575566047321648,2198811232685460106325825199666,605605138510050872870511056527709496353425086527188446097259666996,11419337388778886256195869816426264088528559671,11106816582590939504150934732942698874293722682,34805823222997214465552374582713916,295010370147117773816503870,2535592586705838537842411216449,11419337386788614432134644633703704642472386121,19797969284462789789188843414658634,75530796289642182928853973964002519221832705611829576202329679,169496773129572119229611571943573560912,3723878398533530359980925165137,20203696705905934881855121911488082,2436534410725430152168987401814,257529536695491077269888600,3525783811222792113366019251801,1109328481019049873395005070938,766338759660112519351085587522298423571068447197503069,1339503611224640976504080513083081382501983,3783299521305104727055732285025,204721233759351578494580298132187553378,20365847024664745532887587247627877,1045415228786829455761797949068030960082534,3892315606715947087957032312423,3971543769230211425550576262760,4040868417629307667988055334505,3922026173857911161597739409002,4011157856686458541390476353131,3852701531657929866203388452460,3892315612915062035000160427629,4050771931744475763144120213102,3931929687973079256753804287599,4708143611087643188536600226204884147925507887962152705648,10225384981258663176892236027413526785121436222618910006897,4233027588728834139094244475901008159549565780425206583081930827374194,33102794100192273748222809993125491,1045417887567339584087673761923824240172660,33183923709585428626567723789524597,70157475927621364842152951620961866080333196369528,15577999904083731588509743625510521,1045417888541014099398050326985730058034810,75530796289643645501106762098318963578841927314400257327177343,8564166801397063399298435805408245472586571393,574723100131062676027248107208826841140151016480710274,302264220284781502168407683,426764392713056352966680196,156866754053525090189765082373392178823,5783356175912687723490484310580827963501645290987753025341879910342281,2436495720228595412470688489099,290170533230531735378206348,3525799527258447132141183704717,8564041554221706822344680990775962739557998223,3050387024349344368883466542736,3476367759715174262634054688401,28558900489821458171881489800273555,2109703727635435256167126376086,8564145010695967387958122796378375657061818007,4278595219937474920947383869080,32765309057824266591898,2139382853850607218198875578011,3723877189608089100496201883292,2466273990020326920764349259421,372361697218184384223157918,2525695107626038182919912758943,1822468994720084232015351914145,4040782583748739252703300099747,309522645683327902709423780,162184315222353895374032518914072780453,18012919148377662056769283984924326,950852806093569372071737761449,302264220284781517737893546,2535592584787124941610959249067,513810151120622790387408556,27156904261108635737774,1017742977359174497359061725482584700300035361186455217,309522645611279106643566259,68299575081490318496376755230811536358179126675962292615651020,10385831793732464285973217432346326,156867484299498984165461861715700358890,308310915688428876219195116,11062476454302542833184014027197299820376399606,83085918386064874237383499096763178752,28558900509164714169720502517014274,29856974723800044570495393638948612,9024387426292149115675112204876121785485342576423749033734,90989450219105611668418180277096484963632489176840,93547211899800236180552425447189447659169339416331,85080734054256347578266549797810118417,2535609513438434760912161185554,33102794100193749559848082237038355,29856945013239101721368796059967255,2003710194001987033163353475548103224631064,8564166791426230838143274624473304208562003739,615299647443525319996192575471843457670942,232141651959884472465235743,297428959638095574791593775,70157654437044744665127000751611308148826491264838,2337507670653596706383847399239,2525698734403443036390077276076,51428270743477804872478627728093425790667693594825887060893632,308312833789489389597859777,11419370059213399812916620158806798955855224784,231612340835309274052147169332396472121293380486511735415797979237961560268785,37635645818847963881458,1881890116753464543982989549556,17971525278836934040491248681520645444474190604730525998521372206952668205209467691007]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 22887163535878413108813912206332356315739661641855120397993178148006646886412271972054701526689343197608283494697299841069312101038410506936718242489831966862900005649895914407361898917752454214782373682639448920311460288323450212844451796797233215308763858055939260647662236124533715552478396127595251113901841559886966290426007399176748536252040698691198253628132623753687130266881547546666773164171392467498891075770160442045012290770751598109087417425735802550681238900762212894280766985743609944690706003933195844008695256244821837565843379272275495605229004231391964608007861699322078539387586085552286010817167815161246817300269016352218860056882300384523217759574835976667028274912725938901573990754220695728612385191026892850874057802432338696009376076891531397857200444086231568296897859044825192856898201404735480230909150202792009621843512865243803762297400455607379144782282193575739093665291520886606170168453634067085953886213236198325570564498964647161327326904929675092529157362893071120184410094201071687051972154493459668108329612210783205224617869253646347431521774200765754517308357799890852860351815630790800552152228208067305732148048180730032174981462821457492945601582069523677301257810090195422723327881889338181751300198062915700886291976333306083140769074460401055069347285092065258269889437470090040201763784670315296063650221186560210937655354055349332268924571363809121524926498106307252600548488541237046491793812793766664173644731394067450152085225409706955877919633041762140124591103585527359341119663660807872436586521599929793358513081937761733844581456100351541106482225633703022041182264024007897792917555927685764769949331452769353347879238076604876966521005819058044558721240798504591451212744031158120254568253832980001052531010372709171272576130695031077159576820127419153523276653651681417111558799894312834955762555125337990702384296193847301058896939660311507376750681587108732336284839777545937508184609868043361016351026708973365719573807273710645632409037703834929096078902093141590320215603987984599160577574653287568961225066711574675616548057603516754376401190882134281516114718978642752556192907998012126608673356899232916869034797644773967987071129814694725962182130530358277181541844304337369931092801937038074617085034342045129564547684179211856449339175434246969518577261773999921262047460018832282584591999530174677463803815504745215316122955012979801695844487440980548864457012252355261975217781424739949845004045219029197684763005557564282978633409749019286233363401716540278044221967266846882088491324447891155019948318463334877166440812875758999510369145342004468191627748557314699277640132610207473630227189391836033840435054839976022787268379907881428862437855250337970335330379381308659270242601397021512913718262632731856186280871009859659174848152075496037209514894701717270781938299782106303487752730405258452474150500938949632281626221130113667049115938842868880985685941845902663560590499916590020626917524381117225096256390429449302387394277787924775683049574297191196123498293430049123804146217213002361461594023879446076958133123391011332278433472426716908480968658942645829768664789055920718682665484666697958497152520129400697457159852205132263947145066328953700692737852423412916911428369524446937250585802795213160625424143233308364918941140850043322110096253038771348638533282336252717893469104250)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1137469194478008524330965508321333711951994759872684078,3763492480381408787072150282356,3931929687973529689284308770934,1045473720985308705425324419182185467093125,475120244689819433395429510,299841938616372116359258247,127620817261356670728523753420334047371,170161873984513551338924478083115262125,3451292825271327406945037384813971402068287987311809701653708151234771,10304662541230549940045854631141589,8631781224916569213806342436984580020404086845314576195799,24015403004543931401030038783697112,186099789925761307277362402777020768474,1393962082942531727809469752223893293113566,3644649027684030510063299109087,307104350277216626987245793,3451291182177471391271326893818533462464211891541029741230604512698634,170161387008572761532798420930617418048,1339504276001264583296413718627334721577287,3451291182176098248322831667077205985149433779156564912524710653501820,24015492136224988880823779756384638,170156762163600639212213686384473710980,85080734143402544896157597950016790917,231610684362193748179339436969963322378613961156227850668864470972239241847194,3356829333698259551904035258141292844496446209530842738090916751647142,90989360972564021551675586573812216794551657963946,33507749037381269130146984217125291,10385831793732464303987615941829037,3525793483219698919139366248879,11062215091524720504991338136805409905513210294,4569195805300853827383707629712935827379444309324369316274083095820260457889129580608232996393008373730943478,160783678411246318572646183968769645874881518181981728910068369408096928819045407383848809639271619885224321767612503161731398922816661103103]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14825758543646847830115782471859708598527284761485703565890934596737817359491499733090378759599813746737532725573658181992523098162017744277273620144027452194345627161449268281019614498452712476411574331530666679786498440814871328607796158282866430041459602268932680649934072317306076490209185838271697284100997069499067021003557121475181660381054829872901712194085133876430574042593815477307778519278202686121564230498482107680425637088949666486252128521903171589200933003963569314756729773556604823386106619740617501655246298249685584721260382881433558619817174744842424103622895148106700300570771819495406152967922182849437845717869616016485454650391777564212988024795025221607045885852331528930894475110237930721693401975438748174570673107526715894212822302814416544526894602094323472182581609889507033933405868264660117516365718998229312086531981791160321742389440114530549365350327725979170828235392151420123853946133165858419568984507928567140799381452389065546066094453636283578002400028478872167766561403024838870263442806894634440465447551710665208007751537320447171769947735245263405209803839167094295883605190520806094612049627399740449505349128290548793298033759639917002631898101314346201093397772535648834306194459738640389949881169467005005773976317406016871897967973213986912361148046140926480811403619276212191481557352379298669307457770855784553563147238487689869993458704052859467838619927652709986954730909794166303232288970626005153101902751960621797984234916595014999530481800824191261725121372701810310418513407291583983911604679851220114928791962223286865678127270781125651571487319855940779476034574936764707213820165705474475099915839605321747666637967785162344616538615514888985640529954068500023336467731271341186792571279644313605236564142675764617458789006386514319190404179447972276736930282840097945096524309413002053555721395787474739968370681201566360360451074601324680005115939810899426039469664610852162334716345397416442550054800943598015262175391876241770489889266356486209868572977212495468514665403694350900542960343364456643320018190059880170619374162205669831770559296024636611008545296726379035814010698406099848011616437254648725596686820474146354522988533682409366816181173035522653385835887541915612000953980710984691787296539064208511902255187657259687110428441939398071929954767219638757593307202279856787254100431396824287997951319555686700385336809696790517482505161721636499198722494192926110395181386599917215586949517607929612925346226529063922040593426711269754631064886865566475158450324655533767502745205248560026843133268492696548388299448090644193334518469113998389663242622860632166982867128529570600025537231610815200455205417388862381627863131301384630979955036326346003641050373060755156019480869640381222111394904171964184933930896498598512240318716664469048690445472248864523078711075814347655611209)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [75109576449610175839352366977792909936,3050424501049752415786249101941,421297380602834433701608644641233193238483962482057652309387944566,30506011848044368562140501685609079,279288873571240062810694264,11419337386787721550499371076698189654020072061,291384330431837069465756286,90989227168092828096227656559362887418101805097612,309521760167611957566513811,116986263029307291246060154489382937246,1393962083348110575892619962997336149336743,2387033727768998828933336572590,31436548886215157981872,2337507670653596726175056700081,93547211899798242338529032671863735721818423567037,1677063053378536453154351500834418344108734,766338759660052621676867749203939598219436558709629638,231612340956629034054349577317614526276702736666181302044167865704190248788684,18700085455969759080119069783363152345833504873423206767599060128415458490647497712342,1634235612810014163531036533465,1248215940095051657335478030690127781386894068532060890,160191122354913103394714178018261082843,6277862084912408065087583701512618876751025415540315267808,1393958760278249887178221021078019966640870,10750244244124115613556375569443665707565851368,8564145012689565923378682229689880355033719532,1393966071437904593545410573048994940855027,401550522347988872602542208635648299546243567267109675569011237622,291385805829104797376520952,404842535749857118454600493832395878509372019948672118625769890558,2387020429880185005392179798783,41523494387821772942477210107051216459342895569795176549207100020813407005,706468343837770768138352361939508886912299572096148255,5068785936013400014397254930122249689324684646052296622631186172420904,62072690168974601943350266788984094512375214134110240102359857,6032608918288816283447327501256476476526707756287150531378,93181256578514938248180465604587112315214704419639,231611678213721988273591762740035958691799229744853811381963846709499133207353,37783526016212301488955,170161387176980970845055114904705442621,170161387127415005451840924305407877950,1393962083347783731915626173536226307482432,1393966071031771078197220661213864314315590,1393962083348219529127024393123341791142734,30830500685095894815801069962928976,8600633083084024076584565118247768,18012671524100996942208960666477401,127330170204334846963946597622222098193283271387369864582403338161552900200149490621785058,2831152797802679636923342342061101545848265531462407547373860118726416492348515323,276872350007501119050228733,6277862087835768200677879568247795244546143654677812618239]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 751549186780350039590638901719020511182268378476244836096110674867483015326701276883472925953672363116253822820233041107709524515009669156983279243595416107186063652924103875653025067513612651768760264451311639735774504938171168706560716476206249202506342982484153151365577566227899169343507921726617766978427693239213166358252096450709302841421977039320332823302215173507833285391145290375245675988784764474214638244131145254555759216513081587964458086913973917055289581214809612217180011552480059866702926480199941922912411189583812599231296804448856981839140317280204884834318121550076470726850314925214908391876314445583256771478720242937561630701956360371424353425065213179980882145679240031106941084732328673462759996324904467828472195634942389420850905026948491263643398065554130912217770903725251935123578577772535542864407263777499636452443565050776101364692486485448358051742662449444198208365279749997356737538428708603821424086351897626992268747961790409641106550014689562212587412150935705650925373420445786825810710399779049614924165400050263013280033662291384705955867273382154313120272343219639985238220663462516020424444556757906790411002083750925908326421934769974529218163724145921280924941656661691509250695155040080548477559737252731778664214341026432965979879425434844097566447100585874139030952579344622221913411922216345887008233959404082392639413962057636125125432336578955740619149675967616095487144015846684654587812743156101670858651263635613943212971322877351331449662339839375572326049361983033177308767692600933020662260099629293702824041518347583411299882398181316990540248226082462773850035720667714642456962753827676257001011371744931922565110263283360408381527585722654709533313863381231177401529746283392479791560563352205330543233474665672045506154481175734883144341131473987564715656107721034520529742040213725875207593022644427967474942682504039320048917813739468638952972230862261113734156100834217132700888043496460073369501817641693268373156421871675525343821922555161236020957445340921765789100254924951945357824255774683061876094746390949438043515480017865736407700994630000099677019447478758592709259595638940870857007763232916439395826554960833313144009763396966315007773394053803577803275916492435334619718603459961070583922407471070123596771402663746341922008853218930326263805564664789809249912659004500703466357785885237753137905628137393888872884455388669062725331951344187927801379048607463103714452470462915818980108367804390091464751502414190609592244370252470643254279832878218787051386579612737992754397905069510852424937244250225509370881319617229443360256189006285127978607706692199830056635614852821936748378441136821085030252365954029442327757321383503576218618061705584306829361607790330731373265705037499904240317160830891666257049899119724732234598236115442669063751232809229612493316501976529810423769864969028157507543406543529357976522863655728085081358797526046074043019728898858959920)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15543241089075422047636535508685952204710440197655269373289755002032700477061555594372,28272734626135716527050250088249590586496076277887201999287375823121982770,2535592584787088897419703756083,15543100235230680235674563206006853030535718119051553257230951943364318269874419574113,1043086267697973573002117378393711497116244428735593189484759373715296555619404234419099444677,2075240318525929333052263000556087718054259964913769239245072589561091393916970438,33832267591039696055123716804781511,3356914911587036952786971590151083894284157193346451734754262234703307,25949271445776950733599788203591054714402393778754234270838304358201864397293206708860411958728978975122094046610250804798966,17971532733862936754179837458247135008423960316145750400528411900467196715984052561407]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 44512395869765192700735548363656114053906062111341140875945760999818184965107092345101520570371034705630867992451189453486457296175745022057562892255614015776240439283384035946785867813497167315928737583308089656463936002350162788643595649310457893605532406576244162497070385814994947225431854772496759515933552392425026349166097523168251909459714310444063925113750523827854849482514864860918703047187471546996410306976489920308982948170142876960930818666585531631818318033028614602580037523691651614045111292715556624651395392274438455821655350284509070797950754769623899203389998039118170709134453034512235496095947888218777880493212515880015397504527578766090281163398886665020566182914036024208571818810117771744940869924417150896695300694879226526822139434105798046268092401379330915866086992653204585650922792667575500404070724828733811254048162336603827587917545007032901132605658166116603871828089622862661008626827969032762738093725484202613901524267630853464428550909551603553688994720661183454700623297763056143901887181995526136550055165604624393225645627303673793615961245927806067890997725876518690958967050039612365395129057013626867932513075186992394924624966544885001022840120763942382832138423882146967537023748256021887301214098810020141266836687211453254234662541621122242189500316338941495852619559168441237433486300829988450767477800892934642906578881015485339116777396324758116603933962828552609124638286874172307950933241643836278209318136870495215993179631317301941662983307779195569762751830315779427840949364383827480764676277332349235510121057525714488901590936991405403756724843982598528278190690394203614413251658013748945534550702909872179631464218949518535024090247549355706249088125954783749369136819951568357423628312640553450532234727511835158017796536403615261943826497982870605219477872111020042419665283898160086454670815887564987385292416139030928257117440175187806615052653802409904605339778418929311663257319145921233526038572177047542463709406872619873548211104236201428667471815821182532458754521582491983012296954906460036341646341021583445112886253462223593367101068618452100694456620956928374804631090223696776114483724037200824855794199607651181316980066062552555958883182869966501588626679496400200717342508980481479202614854839098855191264519298173282596213892201360009437788654045705012674259400194209064262106514566565080824715192699445342817867692043585536238150352675128753548320200821490532831281087619554732166994550885958833283046456072945601633895430957975942889623421866427612828500863576878765256955171277488968888990384995617508376315813098261330775778389854149954444218213275114872858474082615203633918501186493439326153254903924676942092174939223058319172716884701087538400812011973191981533446309961929880539500413)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51427804694204890487617830736146288108625285848772877814638215,16530282385046878004874,1393962083348219533963760292871635090810524,152370109874884235514584720543080860936445150570141,11419337390112090129214964938132226970849650338,36749967916137334843043,309522645665370691153438372,499298908349729660140627621,372358007833314454061360806,20771653705709708188312414103545511,17363723556930486205332934054913704,301054999191141112865400489,461828407164722774384027306,19148862829528684590510480895780523,2198842669479695075289219245742,3723877190198438989235613902511,10142413177599551355144972179089072,10385831787685474004658636735686321,7302192384999163925776390898788018,10385792165142178875053005404939955,1045415228786829446086997191256831389116084,10142324021736434843430602916800181,3451264842051072226280522773756194860740831682486178816283852208907958,93547211872572327642868128203588579158054538323639,71786750255154611560057517348058441400,1393962083591172638695784889700471688668857,8337350473814736144577240628761173871848037924311803307707,2466261898843615327814699460285,37635591797640520967870,14168810935221840750272,10304702135972683325216325318256322,1125496570611628635657637923419512651812488133839365828,11419370059213156532984834331007682741744445131,9024387426292149115675112204876121785485342490657546610511,70157119137484900790769870810821612426302574503760,28272977357804578768131306289418086488753294494039596452224447131904419771,231612230528695712928091055482515018426383942820362061295119722880155860117502,2535602256193627681295524734975]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1595641041518907716343957205313335940350636089086740227526932526139516363753468353774559680348304304575824591340954752825774911902702138123002357762233033333343702191323545279271657581318131972650213976064884540404913280307598801166017927437256793105087221349758237872290962300452491199514009747839574872095915544610185038728242694382030510809616223276083291387948673365921033984489470401321578003044792640153470531308248863528940208255823875513751243073388857070301537662234629471285626549652240143535276780667749305537415988216334220400055093410076322792315708921861601038320162653267739904805026564190365826738595528262591525401274002599634435374436535724723477663827581066263068663760410637773108805534200162883930117745352405819809382400074364892962890994646444853942366640334775128943526665233642043708456415928711232679706658395293487951852240672115902943630584402929224979447849015909211258618360127077679741234906303605727048492565067169759938186997854678506999039250579033440103936741752553641336222257210593632284673634090979191546437891050838110586129857040171272624160361292622479158599716978644686995791857635176956666272371120418568619548965144786109437923576412573668780283252130369400441876052662947428346271783498136851112320459142692376293235795490348701012683352154459872812218137018441197920336768946893063539605822388369824312744329472081640661142867733210894020659309393338054137986845989549550274596953506603917406571590635326586700953422585679990232732804579438373859482425318713509406387902043707178282008600194799624976542536189119614894628224310143390030576037193103682689954956942052265694823732767827073858383646877414636213313776983970292584990067678701177344751076668415559280248022737074692209644679134736408341527110800434611669528161693617623035574167161750132134286846662054211769552332675919077207905404221824036418734654212206414833905191369584011195219330796444700441381387713696827011359595134052239283828889221914489427301791312096131322912874150468937590061284181681684659332086281684015647841082904836400588193522740880007419899295763763445849883473243745559030846246750284109449756348891878187502145821994123745173769150424026244305276729231303232500405141370704718892727265814299943725834115633697032551068100717408779729786794560770438182964662619292277605028223408103718297003953271258585653801043492733516010367046962170880602951366188980139658814183337564102437695705011579741703027966033849914066718546439284274997384232685617763164395047015086976663060822245919695730742909941069206748858548054118534451002048017285122207999574278638692669051893138726786506871010278596060076647387548359213847025159222726106140327919707375125459685305649269861172640900841178644103219881155222984943223586381801467053489982646691652838569598340153834978905668024720768076653982731658851599809844792558289090323078859124079893692228712875044880928999369068158725487791911022441642224658809121)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3525783811222792113367361431729,1267801731894731082500184090883,270827720116710870238636295,19797979183146072394007623774644488,5709671415985387303434368606771769558005459212,25070296340731054747410672606914830,36749859820935689578775,85080409486188720408187519901994625305,3723878398533872721526152505627,1393962083347783731915774179847579451271453,251482546468226288100485408,309521760131525973862295842,1219710923598032329034434747573414358165795,1822441189131085194763027261733,20203617475326897378009158395111721,3783299521305122776650426034475,766317930942230799525772519237890546989487469337291052,290175256731939309749283117,299849024472097779043281198,307100218206544119268911407,2139403409131369572242070612272,301058836564314606005332273,3723878398533872699523302992178,276877220794718876200479028,297423793991242609478183221,3723878398533818643129607956791,309522645683385077314595131,85080734143383199721626390246577940797,3723878398533656460770491017534,19797969280834093634738913020619071,232137075798055372184136000,85080734143412216007620714575462934849,32026880723170248698178,2317687330807709024126859487556,19960278077684648135623458087250246,3723877190198438969443599296840,16993864823983909061333475946368096448243968333,2535592584787088871020418607438,279289906697023172663290192,3109856503562993133414639053140,37635411631660360902997,3723869934872201469844639754596,168832158963307725216412276643376146790,19960000754931576289883107172821354,85080734143383199721572292067951683947,2416735833167969238120587766125,379621450331966111025310065,34156647478486546852604745595627890,305886569966464981196482931,766317930942230799525772519237890546989487469337291124,3050435389646270299072333752693,305886569966464981196482934,1257849846726135837503725021560,286549217377184074394118521,19148496354543554003092665999436154,286543756852674894866295163,291379459914890260707158396,276872349863315540217833853,291386101679608872731814270,232139881108455788981397887,291379459914956231404824960,291386101247263308504246657,291386101787695263788706178,286550103253245176680163715,305886569966464981196482948,232141651923873251525536133,247858130048466844135074182,232136929016888057851685255,232139585888532598009244040,284125904961230863244601737,305886569966464981196482954,232136929088963244075657611,305886569966464981196482956,276872349863381510915500429,284125904889155677020629390,232141651671581512439310736,494478995574276826555623829,479971885738901276459149718,166172810664572085596799311810810751383,149555999947919973596730115553278437784,1393956766192807864975043926434621714475417,2268138292737368874524654053788,156864482136420794393641542768209045917,305886569966464981196482975,2525681811507679491046239512992,19554471382127853062145411762235809,170160738060650326442367500825853831586,127614487970904789302870812965138999715,2327604149305917625493532060069,19148862829528684230178511718328742,160191121988429651798424350322224146855,479971885738956260898908584,276872349863344127520156073,156867484368849016611632218903063964074,2466273990020272877568820816301,3119760032732722245079463242158,1393958759223435822679073894143108028836273,15577900838654786720336648629004722,127614488228432588200351466005399153075,9318147621066057212337441963426182932530959131411150121396,493270070439323704448002485,473927257325489637652703670,479971886423562783526234551,470300479866645750128585144,478762960676014545556220345,475136183217170658032101820,2270491568369928514640777886967934911654334,63077026437652619765613136462246833203211031870148444797675968,4040868420433627166531104287169,15577940457572337426774320805456322,127615705291866770207005682755231721924,493270070889756234952485318,15577940472081513693895267054528967,3882412094814658515212719925704,127616029998616328824781031995352066506,8564041556880811969901554489672825284503677388,124236203339915516146678330629225439811108728383950,127614163670250338012240014369685285327,16771205821806619102621641527964596402951727569,127615705321573701272928588130626447827,127614975214273275823504801724095736276,127615056294389252417695153436982520277,137394892213579680765580949833655298956503653591511,1137536423954477793999473423364900642253970059176061401,2221615860157243800842320341807430035712474,152215023827184312238058231641702214107,287758586387105632583100892,127614163769315770942289491918337092061,127614488287874265662590552745855298014,127614975194466234899862878536487807456,301057655846588688633407970,20122052026401085309649434587015651,127614488089768795952467535344506644965,3925393978841785807466319765813920349960055271,232141061844136718886513128,1034938124096259194173153011102744711726433561172556967037056638472629400732704842133518723583]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 268866462202472492484971010633073490333485902610820256512714480655230901795207196634561214316059623048007110832663811953852478327390197623420812064851797435331871189840613584374479651889526971519574536038799604613153538331795135673500658845750773593904895551344612715218866649448549037462904885137518181582514187464077871424634138494894019980601633197958101541216845368895454686071315607871162978354220452704232978123284280934943824106754384151291620712646718278486626445659738696179851462800494284005657663227544696766278428555827596608793502302972956983441453971532838706105959362084286236782821879472582455227573453148014256959747322880389595857121739904105011814691017825570428773602644009400597066598418532747384274140515907732004211542565157266803253541524964142284676195029705790748721867793408360648828080085752593988937129148873805758319180979880024369908758511988564140390675869764572654940840369839079751472624656720442922036328690348189619322483568191343967595988616736003570639526238704013241144627286071177611540878924295410409296044924765063011609298641269038971590497590122885088203091806882473705376947434880099384845779022943454307454760753976956464407339602538318891995500388567230792692868809796885743876150968882288125650304518709929619547731662245244360113841153387766308670706197205356690600109915312033442427611806244659913428124198653395279787244560804380237794256139656880277982532754165277379159460258629887586254334535396286310128040862619421395677588436467934940058096397966418722751816194057047926560655472332521253412049051738409782304128540272613395670302964547662813919825373163522360124323803192219633323321298933274044567443848124420760120941797856333501740466074646033943976299231267016185831861020964849327183354695399172543290311884515458135449354892517600884319134841139516596745823753713462825632879410806810753057411815971257974597463882339924265137210435673211078875307463148405409673156143407702080307447010151742141286761853292263635642718020582447070077731653571730272003577275477565728012369953831118223922106952787141458153220166360226893388749608344407433158197459122381349546917939526115506230668681689659593467881222172234919139668017600142948958876180116172914537736529202373505254207195812744167077966286967997595657106008433800307313384347490392421329135564809793927888695517192170901473063499086938120607449469109581951931608009548307725584830496566073411259030229878066501686355019436512796847389082521496415713070280639826893983023800662382417678640149324641574600547232364773291193407471785252137092283675317114231173475434157622971734063584837487699925715104126946355869875308921822322039742841582480814505131086489287201911907525332358106891197701205505559017021545436874750857822359503926030793718361859184654732060638001286654886072494743317440111961889770590209561084362495473937194798719461057251282034696460713913457505725647053233682998394413592074560219912051873464973748842894371155134675645191575656668095088582664771310422382523142089851881850212647853803819011442452551236904178576915722573341250994377660172232003298299860559070395900625951978693057139834850042143985386113401890128528395253414114127037575632400317159294140742130563906741028277992116163248136129357582623004651586782528751368402083584329001960799334116444184866976350889246224728996242458945361510336144712716122937592266132332841013083737195263976351334111837868415213027984250665379738130840735582077)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51428123599943099161979948488028671369872897715255328730425953,2426653862805210472367416289910,170161387127454904431341037914886777470,2535609513290716693142194072215,28883389355890451371869636589136621,2139382857244862179753859853046,6277847119133679096919385939636777745551550298149596048132,2535573241531181136991503690503,270827720116697672877878028,36750202129710532733709,2466261898843615327806377962254,2387027691404438459362821810959,454573966659204268369423120,276876482906941517497281298,301058836402119036642306835,3763488853160849721467804199700,2337507670063300966395765467926,9168649468946554613820105131862807,10385792173607021534202577307347736,34156647478486546852598143961934617,16771837428415488374704705790241118760609819418,3050430551729400572706068671259,301058836456188620181383964,39881383658228796870613430416479365917,15578762530761913880498106390686495,15578762530764275387989918290946848,3763492480380958365525487561507,1065633462877461723422600867810887837658272879162010407,3763488853161065929439658781481,10304662544862787635142154567592748,2052710853540527898024218138211603256322861,70157788274191019820771417652012975373599321860911,2337507669620489056423518808881,1137469192024665183064983346512121796435377326267706166,164843014325508965640800897648511593274,2337507671391592660293560707907,127615056284466384419475021818585295685,127614163670274521694351237299176614727,3783299521305122719464814521161,20771653708129330714983746105256780,20771604168764290551527236701268815,2109681964609462905016877591376,33945864616762796944211,36750364191117461695317,36454369591613561252695,309521760077504773130824538,301056327482821820817910619,3050435381382128947448821459804,34536232493511633546077,291386101481450489127512929,301058098604442271745059683,1361292982525135331724626273284991857208164,233954512971077338478296328818024557413,2317690958323325861345359833958,170161387157184810844229640143780195176,2535592584787124941598073858922,3109815400085126236027799710575,301056475002731210129550193,93181791801852196870971846927439979839284477340531,297428516934256602317958005,1125496570611650429681560773026423375539460013047950199,3451189148238760115438208060003355515347982124641492524202321597737852,680641837828534723941344348956077952314241,2466258271770936576136882170754,70159126324348779324917061170803514358843705174916,276875449727126210991500165,253228319048638126180440218127293557642,20203726411631174452483617416293265,2773112635984218767575747275667,301056917940763960295828373,696981374021624009375750171038802935032727,301056475002685020172200856,170161387176995478250344712992152628122,170161387176995479578258060530851785627,20771653702081897495618820637731743,165508440015973535340555447336674798502,1393962083753946955408824675698279085779879,270832296386564773354941352,291386101679666081696852907,19554580365589830831756183861210033,170160738060637027225334071777197173682,282921849910760229281213364,20771653709336485052612970624854965,20771653708127116889460541627575224,297423793991242603572079545,301056475146855194298428346,142243623378374542994357666754083171259,142243623378374543142021697936866421692,19148892559436278196900187464543167,137394892213579681252556919636943135877037246163904,257529536695482281176869826,22068024277871707647563658317736900,80425190358527951183482864509378931655,20122527403839536662275987149827018,28337495925805704817612,3723878398533314187198811384782,276876482798848541182438351,232137667174925385668242384,153831611512212483059931071643704397849992991779806,137389718092239824094324679470562320257873286441953,1125538957013644744832531775038627776122556255750990819,170160170024418734115423835187151121380,152877447344653870125252154416424823781,162184477570773288781391506868415769575,17485831501983678296278473395778929369079917545,8564096014688321233604334018980980594627161066,6277847101230150202472209303493144707034174026096926141419,30830530399284500495442688662481900,22068380863841272622072378266528752,4179213021146171282445290970512879350907499051745153672711118030416882,127614975125129501375487971010482809844,10304464436973603352116523476757495,3451269786600464364933410586015337231060275098166784885936587510426621,232141651671581512439311358,1393962083348110550503849117129264764824575]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 653377101593995006814169109663611928855868401818010863519439951503721539206466049658113527341850882988972282791759709758734912129446297484975322231881058973439453056272697546150389398308021899098515310028416449931174075809036553834306623937940532973226777190442449803324041758309434701678700311326675387844213710150108408473099851313374197608415684598183372917243542765808025403332532662305607846985034820047333355944741203775916885159409620404354170417680485252410114695422506527310106096700884962521695507032379072963974486053399932393802039157638696971997052150937768755483467923736427425892721520095502083789149976141375149577882250588306518593140866259031463414069486979877820290589579757223748467958069093945656311267098494862321462239569498209828199783465845278166383728037086864316750131878837048426050441177602018182923076356211161624091919457965507201060569010150190778424814288883366607643012902069258706541697765915885814866141084819763591577034523969331469168701865700630409612726316771035736175171389594521841144500460715517529171159223798782755260963275841017706999047220586013171721938555208791398099823614093562986904205578601320340613566110336430363421696565206899028613065186846613041915621546768596274318169795626304229846255752238816783634557142805911250968029690763614261200454748568073529369408381426421532288101635261203387520985271843517182265197083268213101972671915952741598891612173050824522205776618445873443685392965279150239271429162406606556410536336432258596265881687284169344617684093886263267380983807394424843094728898436992451088569880433434531400674986027858989466961624513772978247953092411079510119236185155350994777369176668238030414214303801089589171142412038622859559680743494331863934568440392322125752272990332940258181932925861952661632928015330647006157061667578489285829146061531566607077458693311317129664245847376898268437693226403625452395665089651884986789838754015937239581234442317116987975874575087506899926012104188711578377077105757479350926279334206782262414125481886231211570550200656630898654867773023231485228733360035538711551606604291516421447593969789536158472106189819789171437281319072271134051087035291131825516914915661616593966414320549886337201146807499453543174395669045151678854734847114498845004641069857178542015327900688755442728130569188966338574396508967856575174707899611038110529333713318658113578483420748848850036500340128254766399124049718223756290288638115872594468955077163902184419847154503297889932456115758995133359840391331967123492013544185218272256208228292906232446150331186434402828397302602701407145599612616016138338121987344488009886236800271952686190674647963736956207217804660561175522583469806899008939007265880472880300538467802748516467643449691030533135913159952587258390592767578148586347591972383982755981149459590724045530699747646877272890786383992361035873013286586487954249876622232682208134914249740388906439958631678976569001514887506818983315438125914000779029859771757477452072894935761879486474898314926207107215295768361651418700297923696188010419920629537980999583894714346737761106963427915946073691310367382120527889556762281984875868868179150857522021188336301769428146167587181040916469795978407365304060994380230933935237722019060369306096743279604218159626874016070140836597614380359897898982658065520064706458140159290561475876228349)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [9813460480007018007980437731657865499548986558,170161387176932592263789009377164569872,4708161570018469104099984840787745068818562231270084488477,145067240591666200990370797884399528555105535700308,3763492480381408793662777601366,2085377960764937990516702100525053004623191,15577900838656557824017485021883739,282921259470834682499706204,83085512698250257613679501540418432350,10142353740759858429859604718562657,34805823226624287072301441459662178,2109704938332592719011907382628,162184396312374598846583753886278888808,20203597646520142669617151785053553,1246936171732217547737630634179492702465398,89162127075862932538503492339876903354139042786681,3050435390384896673355184516474,85080896432389933723465926091082083708,419653482983668246552830839583884824207131960854961153899555597698,170161387176978552846058154232874282380,19797969284462789176591503024598413,153836785633552338595481368313203176173589721558415,132938378350958520846643255107402083732,162184396282660411125807307862310268312,1045430517748664980239716049481478433451424,2134500915769491979528246473447562137087394,165507466361258010414559547928082394534,20284826335856732030056890752544167,257529536695491077269892520,272039156062756743654944169,252695752418821783437716906,281713662087026933195386284,2218641246004390540355429215661,232139881090491989483892142,20771544752475598870049586455522735,20771544757314843923370255388257712,20771544757311302148508103154347441,20771544757314844211635815912058290,232139880567951265929506227,286549217142820971910409652,232139881108383221213965749,301056917940715560309370294,308311357635548745169907127,308311358410205264472976824,301056917976744357328334265,308311358338147670435048890,301056917436312402043874748,281713514026667976542924221,252695752581054724116065726,272039155990699149617016255,51428123552052613509920921664330326829454913046541063001779648,20690395310649797412246706624409025,20284766925617835291709929013915074,275663423106890615898811843,20771653708127116943503717828668868,18256070309009600186567950853352901,20771653708127116511140561415056838,156864482076992417919791688320386739655,2287990064949570415098832367048,170159439808130009804162217988629474761,20771713134079245089457077449928138,51428123453277390592500365948365054310199512283325955474369995,2426646602904306439923156004300,20771653653719994248053072729222605,286547593829342485469867470,19148862829531488837907440046452175,2367224278143627009402813296080,164844069446611613178221938290722385361,286549217611371267902942674,301056917670499582667140563,165507709819502735237403802129311739348,20771653671856981081751415217466837,1393966070626449728895798564803977606999510,18824344281917986357102609252232663,281713514260855157166190041,11419310162205418783192075104386921379928223194,1267796896192209237516976696795,285340734711847585269067228,165508683385070857609308032103148957149,2060125676673878196547737529822,2317695794026532262255941135839,2159214077718184301596677385696,2367219441554904835348055993825,137389718092242484091987399051076982108824742407650,36750094003724708785635,10884048715314893733949466558861650835054931430,939920938442209291912350044526231836372641509143621097,132938378350958520847093678841813544429,2466248593722326672720104009198,20771653705709265466404065391947253,1355837161997308678239088634889386070126071,4090307436956430621619302411769,1137469192024665187052910277078966180509888436153200122,574723100621700853784046945889795875252071190927388155,20771653705709264871911314071498238,70159126455017872998844341213748784142326489394687]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 673920744034838411460653714595139396016964037433017496934144104321346523999480540305076154425214021096530136069683380801347016872791166919660728184981369139524943213391825019325226106770092771045302879188662498901482548092389883289896779862309566746386495629170598716456326184164199338821169001207288443917961944621046121133492935674435581140931223022151912783716976125804585903274058122216351619691874895417063232595610485921083103103731732212798703737444165772661535620360264777394667061772455028484899390490293886380747790448552902094861216641845124535970343157878043504627575347097893541518820278009840183735696230619121415195361387003390334276851222105119745175404705053667646964925007621684805722785169705625744153424906476358958472907986752623373069355345209534183967951473639740327565952939736578826821448056050903465840571107734663333703232737325651948093466808663558583933912273365877154421315206688718140236034015255559970728339558971918144699403927282149109877342062381389237306473209933949701677297808602552832967842054931840127340763573196044209356521879683472339410549881807509801210798210452688096977729581432743986357853075234660876663177334491437145812177751727236144146943143373420691357276978486383452603305313664318801325335849050781842614529310278391827937064809048034269925045327571172919528855922244226480777381825591369032532840969203814145180307767670576537692808678547572825249977423802202679552723493129686018460055280022087712757096715599455486562732623076142194463191873145352735642457933197416197926458495705823173362945786619244796040571334824079018924632943625261431199981197605941229025556445029153896095034326782208831148649887698991795214160004838725163756250222736082863974193139393246542410704322378183495316541255275113904027965749065913349051769384480342089961545601213909089234375220965519590604603193344827658202419614397449968483955745593786601436235285645764238211686700736247310861038823063916064021275196795202069746910560448421779862478443692514987915255360054924091786707954917890036035021912531335631198331245506494195323492206275301778966943466477562349113981667095010315383767605897146321233063037774009593461411182137819291598089018679194268200381348700809358520406901626475762737182172590270773317871895462978624207407001539675113933404999153588456649000267205711045386452613473156435345194855161499587141861050347638909787851315976335597044773450405895835604023886199375528233690253499420061872472950456061415356625805630016882377516032461970963249920205837833283662636977048310181262431234814783518835475480697388495323241390066425331169598749717763740398435589774461812171009737739594612736829945089977390607271088743665553441527750691225088170230611375650918485573678867003239080404112028291445673612495084301035138617984727587254277839779369743518785313442609647495486813685182718929208356977369285619103765285539958924752679342062278012371791290099871793089451967808990396543745251055810498056208959665463062255234571303596418697545271043193477698486044203406855097945377727049517990289907817875566126798537613618669261411399401180663110411459108639163700172852126209613314499666592756875872565409083514961812581642292999746099595063882002374273200128908631928485054342573934999678666)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [372367600248352166950612486,91354825628433684288647856051510873455218552483335,15578633800721390685985715629993486,1372170050994901727916611996568653210627600,20771653708127116943552117815127584,18662085013551253730998051965775393,27909794084459067988513205472996900,1260188561508044662557806244402517742809950662587362864,19797899952563492502680210693828145,1355834503541257660685251724309160362257972,3763492480380958378719895531062,20203548139802003224431331486215735,20771653705703804473467728732106298,165507466064124594363943468190943686203,2535573241236087290393057340989,8564041564191890564323170133815829575280176702,2292269639852828987608914107501561836252736,15543203984942636870985662725486788235594932790914955893280030231198226121702480588385,401550723141636720854667055739957414218094830708182029220569296486,127329077408652281525361434978003820216613107162827554488556952854882355720228493751266937,16227829388544741314335881478286970,3451189148238760115437111666106500001285411006289846161720026070298298,70157788263299324325146470673346501710209111535308,924955161943653251534740723546519789841053998885351128,574732601542172836365844836001535143896088248812089049,6277676490278754709719116891750995345894455456929145990879,51427363335489121111626620208240013707350606745804641486024416,421294166408064674394790149033374868743118065204253517562611281633,421294165647860074389151929220130066472932559762293258507200540386,28272707720496525065558228892293105638646888804903359474733100744014343907,51426725808363558581986331158840128675484875044474536737156836,421294166408064666356397322906668963631756454791467563169403416293,421292759577071347772750114656513749448798830010189587404001947366,51427510547856898714468328501273632276109552841041678936878823,3050435381234500951667375222504,152879800381495481018748309621868343017,33798380764743577284331,2535602256783437157868979105517,222465522676181211709353710,372367600248345565317443311,20203548133757374468651537496289008,18580796900674631542846508108230385,18580826614862352319292532076850930,251479742346921315980717811,16227829388544741314287502966664948,1238070616851765265771812499189,260559193819518063907256649586739818230,2535602256784031650620299554551,20122052031232950746485326079209208,30911660040112826115123107255889657,1285058431949640880036041809250420136488698,85080734143377150074437397927974022907,16771837428415407284699715253805425835171950332,37045295905904797953789,36454225456618975276799,37045007675528646242048,36750364173507558911745,232141947287973219868356355,303473293173883981778661124,269622780343197370922577669,288967363929986208823783174,288967363930093964721401607,272041222350294582015569673,288961608239590436782485259,288967954225796567529434892,2535588957566403742007214223117,20284846157406093997267266570301198,20771663611646397776527830770790159,20771663611648759500205618924367632,20771663611648758959769265593397009,421294166408064666356397322906668963631727440571796812069210468115,51426725814350965548607857947972005802706603929555767223693076,34092880057020468801301,20284776819461282529396494010691351,3451282953448574014687046315342148405075812985005115837995252891037466,2268180606174235228270086074139,1257898212319074416781253979933,83086567542036202758975018541637971742,1285058432355259336156262848037075981578016,6277676490278754709715128314416493933570375424676744965926,6277676490278754709715128314683890190981837172086254972711,6277676490278754709715128315040416922886430607798980357928,51426725808363558581986331156811422287142375085019085407563561,51426725808363558581986331151699878682472817931329985743138602,51426725808363558581986331154377206275010850203905336279609131,51426725808363558581986331154377206275010850203905336279871276,51426725808363558581986331154214946998181636840513758269648685,51426725808363558581986331154377513322827842789602500168429358,6277676490278754709715128314416489096981491107836698668847,51426725808363558581986331153565909890864783386947444080881456,28272141502371922865639862660804092144632228500783498329947579048631512881,5149771101163594315053303513645586059134164876716281293462068564111154,679644808899466458968584258727339162208483948076692039429045989171,42186924860732164628916662383784646450250600387691209096043910864880054068,628634167622509071661780214068064704563379148441544768923557474101,4233132914480472562034625000686917283026807271071598337261737953832758,516739857724667060795242309654164869660007720671024322450933002039,2638438566566199627322756644192857483771518969010860696034043096863093942922358584,3451189148238760115434553547347071577219947217167913196848431614799673,28272141502371922865639862660848720860278803591684537631297929411539808058,42186924860732164628916662383784646450251573844316981233393838341011844923,28272141502371922865639862660536281717202644101494773335807501539023040316,30039851290380772363031492066176803941650421196326908409818638071506612029,1897311299071433049008715816276591446838777149456699717231674597044961068214169406,15542774161993179537479399966619018180818191653622194998719507459975420187343397105471,47377038113518668597067598792216936903446891854286741352761136300005044032,30039851290380772363031492066176999966226435294952215207486076701756665665,4233132914480472562034625000686894686150878927501758972554908133535554,231608917191609609789202176134265432248883643599289409299597833743314221051715,5567650274504429231870642247494390332871758812825214342824156504305476,842214021490778639426195755576992583002316788534145926649680121013407648804546470570317818475207541960523,156175039006834998816327505318068608047935493101822063440918031789487789081348478189481804,28272141502371922865639862660848709968583307966737558964824266022134787917,279557612565960999937579970860196501261999833406161680021095342600810856230734,2327604146206468288962841554767,31804719861378279146995774404210512,20771663593512510482167651903745876,170161468068913132816593709387502071637,2268163684311957701234832453463,166173297392877715749373352952719224672,9318147621066146431655780627772111247175246681976392265580,286549217611371255017385838,170161387018521018301377976864658698097,20771623972177255710594052300746627,28272249347095707815536942525754563405919506715461175082071299431607873412,71513451176003014012907037146219702388461886470746922417270668,6277676490278754709719116891750899840607131948634667790221,2228552018101857063571050999695,20771663601970563838870535146581906,163514841440921965260697907628930510739,170161468148154593514873948643214241686,19797810808792586350884825654636440,7699832327718578519345971564739082952682110013353948426137,93547211812677980146130329585905890732225097772964,71516001443134824033343398254051414268628571619610722800119720,1361291652080046417786119742300772282412969,1393962083753798396558595726098624445165482,28272572909244256240567088115530975857923476614650413255424390299659841451,3763491271455481086051918688173,1361281682139901381664117701566247815098289,1225150123907667871725283751232805349109684,421294166113747699740211247517826365507051975394807137056769486773,20203716508110269891645457758695350,1393962748611185204255776962147496990093241,1897361964405568075783080422293973403809393009737918836500511221004160639129923514,1339513580597145970206311195404294594506683,127614082669357688229287813686084382653,170159764376190388142032263774969278401,305886569966464981196484546,166172648395380850718955605795236360131,28883270503974387830569303226494916,231611678065387979351196308701945941130134746313841999280674181348254679347161,77750869672367483074521887210095340201422471632444276446929693884145886589565606960143896744756067530717307047538101663641697684489309023193872187600895]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5761470308766144600087869258106499439886621164147679421820377569360626337925720821750955548026627117926096582079726217565635653830318572169711366065912768351001537307874572269580795788806320687206826987566743761081194606384784246802153798217106462343574368468747441079333841904636718430077447968882930901425034669014305139739437368847584753985178441204982107593923562409549411658564391103959613860975209390633328826141688214685042269309589675541469073783719436374980417119132348278612425244485115047053937345016397418651678788338493945383820551203482199019185208372593053153584587991147854377057147467391546312000640637096604292818789659625009270628543933667200059681704332904958045230207292003798281619924034279098863122906406253594782520163497406312909994542897416813658461245792126233577930781780793263986854147269745496562134144158035693126245256162462423507914239013591770714432391699716834023907437256677872957631228990055726403782491365842906370196504919637399012478882421191131022394300288664521194940467288498634673554304711928706815379516730165634734503211332076582844778872654813615700128836585570889362100208652181410705912650021424521218547514928059545379892416430018976599085568986385855042069917053408031844431436755363163606195744798555798849062199683502069849273800546837192602306788911249875779551126016768106393906793830635577638318876137890139372760882358501864494925708199216345550886162490707098056979092618536782263181344090019485602616652195976663793675479618325223722111019880587483673651265396423082593522527768678602752409913333336452870865394636389326404017237856278441139436903080487158815902473365766538913706383481494052644914114836406632439044870166169787029136432913911437339129502593629366693874400427302525457207644302220878133400362625542054424151346296602633208457133990616057949645999198368508501647179083010187029927436132417845768527360075771808296131814460263104027099803901138038439194090070021324993224576116659243083245452013547925893545547888810019002107081808450188135465513940795151384600682794295794620352880250935530673910768027695351020809365814599735022641984703454281547126769805932434897018861611281207348214533549851524406079725878035051380964725477166429312936819970959944586139088474125473610003080222408491017361110804813482750123907334777451270311259280768286435431984919251198550541706429374696247140311186392098986701106884570067877505518924361999545691625018384999931223094073633231140377023788373354474929317657773000934931438092119901118896841897871277373553100296952647978491095320996069828259773015047173605557644681662316403293634439033908744127664857982689209686310418668350278648887393260659350344497859925013986378855802841783608030615584028007713918806006232795972365516199758161274144678350407585587631250520782678842170041117299701076783007167444576032164763463814908110585226751479366780630791566394526458072865851315078452027914057113646532396338990382580836618856241212298016943582163129058305612811489544724786379976859361312028813984312070002998019488048223818552704129954981070480664530337592225857053995503272459689240571375637358318138966856430987878241659277208976955351379412958609728525696227726015788990412891178864432977886484028618124349211741699503083698749275857397196875993154635343731580596381939448053836351451981663950449242016282631586041109244847313063092605559540396019352685066136207312325419637321474213250398150029232103584355845209187940813604494674658196552653211949025542356476883932861183231177021590397)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421294366515115606762936371962730637790947063727261893897993105719,170159439798244623377173404026908193080,742386208389167045782591977319264368012692225432891722,421294366515121594169902993485533302555894951673066104618904498533,4697649648488165161257115595623456677404657375622436090640865453739893611980178318341341380556711034929590732,3451189148238760115434553547466883541086928576255542901089459510751729,69999666938430972973484759020732953121464300656438496501227192681900090374774496560446435955412283903]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 31264417874765928909792937347053944096040206389080794740127595572974422932432587891827455298286953423560483469969290575726783586467584344222894421569812201521781736036740233410680006143199245926503535497081862010159638886118226746095533628849084850195923860866547947249464437355964494228103063213345822713370895901708606769451623984923812079082669539706896110998071442934359781869805734588715156488330744538096931854575912524328861851912275145815966894021860181019475077225849933982724790078707161929980267844199082208541634611878104285585612397260751655900776595791146424283573597854477003799035170007232604694382629697441909828000732762764672333366128656944667024170617868052757374365374005449287223149516263806207310850595794133028433079311135177116561199152871204712220106319753638411287334377693238968450225768732719482056369930529929373557196594153153856216194336344625661382488719057047874037237745799523411282976936032530949313142717253630868446295951025540709699413861910841155547458634364890103684019886300534752303512209760884372130676966280378048804626501926767822028100954462804163955090849905428938617741858505099345600571950185204686865538360104984392777841531378562280045729616219037421425243739107429449624099906803507130493555527887329167490616814721041179636838153910215788811214702792564983333195120979505442092388711815585778699477846254263124803413280617988427615135312759760257246753227990337280801160872242333593565446601764561823216650432270951274945206232562369822491563834297689358051142195586379090179524559223620906537132183357533255663853777904546391553270895153875511712571327397853049895541488829635306412922475925917517212899748513193964786019662123215811845255881714330163105153843296083525306979026995612511945672550669014701159013148898310283626654622473139312319295611123551942010025854390002046502288983012920284696876002504132998358425582180098587253655748323013963853906099514532923592186173155334287825595665132892756664535908808633826029195160896678756750359071547165534718194959145909623553449902440876019428961514924889571949136321962197530118653611121006961010598212174067011278918584004035045952984681484227266385971948680590354208701192830365519589559732568041090661956224186670020184308319987838628380999615954864965210888933221090144297329646406718021041327175783977168442044028319991983690600010235994199781109044968526402065423063030138949673716054999419400676080378946536611038694046782779041729949655555557723408061106380282558098704298418115907409170719858364531066220714984910688167329823402792393509110866657121713485326427204595513059560987551879370350613225337702263489792179826784366322770659420664232362160972495460054698972309096429266433348059423695016120925280016308356899301967342923217322379228)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51427534974989698091178756343106767299995505789079786687345266,2535602256783437155669955850867,51426725814350965548607853959395285399343607470567923897381674,12283359657202439188450522469478125597436721848761995965428256474765133028972974520689171842511659,51426725808363558582024450095094720588375553424151046884995998,1043086268305087273545856113085535151555534362076751312589761063655793257607109473181409522618,231609358633771400597430839109410230439284495090587569981053902281024422065105,1043085770981850863759213957703287004734676298667968691796198590370395443080251432934453851103,1897362867153801499911326452478448507784086615484201178632231479858343706373698546,4697642929254072237045610318823881855023504529928929606365134887954715941339475240492238943275407092045100031]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 423151334023625815476364386935890282699682208425517489725275278633041423311125006664008469072819058715236934815145759226583211826658163702598765706312819759126016272527061047759167275618692280526233442123462216195878267115859547012788707370288864939798527734179129950353455552248398036448590599561998815802714026584363075085932068359980000660260606092672479395355137270293694929153717619735969281470035112821875133362961106410989471395462889955064975448839020438603622372590015154993131317611296868979447826404933256224542403563410188227678255840412173474962271432303075873498273105133541185100539036589882639826722773464434056864969781429640911162183216309544491180058410736369932010593249315561641764103907931612957444183291527057758403024267927412723876717070854024884400031263715843928143495246530847643505100000535421232187018953699114594888293424984663368217714842641274271530244714614393093996057192235262041284498142025418276089513183812906073167174279870733247920161656451600845014772744608465475773177474479893684404546048617118900371802607422534658354588529050997998057413462596301531349406105309276520462991753243416442170226222100273911308203373415113547959227198232175096831361914264424795575900011574710728565552566801330453037162232075822253115337259514249143253553648250792592263564869827073682649013706772581691395403825212791036079816023064204607482864965559191616052334364005833681627894767831030796391266964344669763923866329762816242499090849124524805012063066722044316323745944167942197436414698325149165877443940996724042784252123876383590557517905393377071142626275272722710651932557354626819319389353396056504548065185804085689651211575410210396791760002592176631205750893063349105027005957610189832236483281416011836304846006346425634608290427781396155486988208484655396042332141004087067363825632885763564569502234898140218735546944190309726242456062907278462306929422190521193888509313290533276967831253356366320173540834631727348505609455556324268363670283877238001045402515135717776684532231379944671929638790579421390683962529672048813449337114463023507656879140217647852566413641889539273651677069727655304146811458145261403670161975671489062237547602799163367346923514384737618697695020615616607518942200704282781545204014431041447404853479875402611879402624165531939772535318949814454628270727227182012194497129191195500810780011254413521498174646739441582211062607372870473832015834052012795124801257239183069534430675696094619832305452457806671819725966372829184471584292558360661821395538845760893317643070995192294310060601022685899831488298231689361739071327824207427868808691434379687867413253081116479569855707494825587211791647867871589567375416666872859843619038175963733156910354188341291707416323533309821)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6277676490278754709715128315030572640084882635019024381017,232141651671581512439313498,79098477787631419938278135422956745824,6277676490278754709715128315030581102565619937423247324560,3451189148238760115437111666106498672057415221373973257912965789955481,51426725808363558581986331156730322321811272866527258111784424,236612725484605076769564418694934836715,21156333208912420983431483441186371029190268865857602303876936971421958238250783344961488544878250748640028902912604074292733,766334009467542649512077625781823537071532436943025663]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 8823369350349399736964885822321963531699188463781069106207054291922629511036081588828928696350961651784598761464508328005294387474117742701817335249972053884067508140814846778232019705644171067740004164556043988798897806544985791835897407088163284520713546026878499439031891975350630741482952830561448918899043753842417419043562834986018468181724060992681120690590908854108835319143026860972546673439342905487204845620506134124938162117549997988590542210719568608728701460827054312434708032150055149107268278569977781747122261509488294898577681876390656940480052975817831695847917266303478336063792137775488127568444349285973955413156718560320119038551378334180131023145192675982139485933027996022472144839935110345510677101745614768615823453235875854873697411379266595092201362073158422197260383489210677353494642779234465783164772480191166375188204872400447609786025572779886504015789083761179357460422644515598742533707434521829321485248449407680334433907701634336026284494093436479712326181129906650874827457720734126476243101388622180396704279994505650760718296714011303228147572437492874935761458004026793704270452292754077783169965209430520197033572813933417690606237870420554042979859640953208238671601745727003544399407147937317002865596067392895942675181416567838363782031768149718521761750358418854332999752472770730086097846957337512006708160178836261719973199967333582852527866761279831749295308423163599207585232777656277120152052926697559118671416937516684825312609733315406144448379647968854539196399452392763864073996942489402831576179281714595963277396475323186121595058934163686237566729449433979181131819807824830589602929059205522712486254348229223709472719713408511926537389349947379535118259217716184320010742358277955218219401010454962696217481773408378272894353676575096578510482215580036000592574368406215155160570874759062616252010140150874775178803213163414835370107407150598527571901226238467466207002071248786264332441349688101265891080528318439797494488069134250001313311001745371783975280466385320858544148354858449689670771221645755932442555687492001496370212710673313809730001728035957527572806689322708627693866410012887869336466884808073271713640927325173805538636180073900209142738254011214810924143251201746919900960862220577636466032152173676023176631547428814417978804273294800716610597885431497119506858420421663145495640124919330069443628825217679985341029082872875291335412262469482785371791913814391519016038291696839367509649361756753111291107350193968895099226813136332880036342172038918445315865275734417643314822109282632412750393198199122417072130414579764171240414841219438883015855598082103599962074925534970147318430181511542218640801277661962430536936595679463947385964557974242345008280)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [766317930942230799525772499393373218015349566535415418,766317930942230799525772499426014215144944554252482364,766317930942230799525772499377657182360359387264235487,127326405935048126771031244529556717021804130121408267350573316046850791526924853510977533,279557612565960999937579970860196501262003156800788581735043209397191761508351]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 473682773144359493202151794817653847418498565270654055658047515016185075799407581923598128544065577915880573681862064986403154722256523818519826130660089117026873697557235165446191275755088922322745442770327717580909059043825364632292568876454248833538471676397411657791400900758896216871677804499592905729883224430714172586126224088127159331223260223904416491939290381300840049249496497535567226548136004237139441267864561829112262545050074522863893558888718345805233429072606043366517811744138165736509948964804746918888678432758884959151352802189582655366143482878594873890441715030561598425716076607185771040063078126676432474081399129824976810764481151928780382652974794611909205592676920851447820507534827335365969978195075798513465006879648856069615819579925653324050306832035127207231585640539164597903644773955797143017079171716279210880138433679250398145524366502983179499099539079438437193680918740144374737733343783360537855881436018771425389424539213310394403002648811394151500889058052440953820026375867747087998487888123769540900134384125334036564401934359750946606464545738697444319910565661926144201428228814171082063681218760365731106541912730645929420897982716773732798028648794689771828040483121925076809541556485327007723129681336476149086567860847928083842347711510110590557388295630155094293700743390609996203726305074456108201525015426073253340699706156840119538155920892765418432230262466429200075099596717784816434025605655253485509882761538143751200160933576945496109715837329503740992134560079885622978483199507552663168081704974831531804415360575675707896443297757937368223283051300172000335989173807568636358520613216685417150710404417231786316644228681489243797203827160182091717753543566914932712450644175324491611451930014455680808204064112699640520337364400512219067754986045754015565940963802748310586894496954926196809164845595499635861410662196794278540207375575111927246387896461352484363478907712818297961281465602977134599772008305023999219875686167911020331740445299698912220626842902678256040763408689901945700017440114042073450287087189581426652948583701998241125226883108364267699193586134438127512144795869318777133326071205669958886645306566198217396783914484179995129326232571732000293974434547628676802995595625905658397857229528667306747617832065705435900984370030639990258353523767779569440236733380406244120836471277706759645487625017107856914790172458734499206039967096757124100863739023575614320323193078023777155272600570740391740871400529723419704180909004902040148931718577029721259408431409898149107720977461508896385775129832407377175420548260123832936805897754752231189911918263137538841832972760724667929513841657941106190442020053296211650156300202074181381508638840645501183302092250070256)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [93544669304471533145235900795705454006515310835739]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 28 s20 14336 (Replay.Compact.unpack 28 14336 25788545857903324061700156362294801531926806170159732424234489626164641145814102712212208304553310119209993103843380889925970039134501354388465)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430743064514267374571764558677622788798270303740924587409408 := by
  have h := step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))) 14363
  rw [show get s21 14363 = 115792089237316195430743064514267374571764558677622788798270303740924587409408 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have bit10 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430743064514267374571764558677622788798270303740924587409408 : Nat).testBit i → i=41 ∨ i=44 ∨ i=53 ∨ i=59 ∨ i=64 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430743064514267374571764558677622788798270303740924587409408 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430743064514267374571764558677622788798270303740924587409408 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430743064514267374571764558677622788798270303740924587409408 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=53 ∨ i.val=59 ∨ i.val=64 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
