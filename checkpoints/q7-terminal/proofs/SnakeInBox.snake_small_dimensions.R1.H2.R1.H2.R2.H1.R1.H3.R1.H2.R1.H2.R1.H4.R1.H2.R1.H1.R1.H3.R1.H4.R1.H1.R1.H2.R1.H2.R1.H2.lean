import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1105927)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892))) (.fork (.fork (leaf 7379454313395251101828) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 7527046286980775231620) (leaf 25840603766799))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 44532435656719) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (.fork (leaf 1204243) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 29139004465171)) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 7822230220957683957892) (leaf 1237015))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))))) (.fork (.fork (.fork (leaf 101715094462613) (.fork (leaf 101715094462601) (leaf 119307280507017))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787))) (.fork (.fork (leaf 50029859676187) (leaf 102815008776339)) (.fork (leaf 120409073901723) (leaf 8043492070650799079562))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85835946946058649289785356) (.fork (leaf 85837127663781805736280084) (leaf 85837127663780156267462668))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52229017165839) (leaf 86440483642843358226989070)))) (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 122606218076311) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 35736342749201) (leaf 53330676293663)))) (.fork (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 53330676293661))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425))) (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 55528894275619) (leaf 55528894275589)) (.fork (leaf 95119098552483) (leaf 99517145063587))))) (.fork (.fork (.fork (leaf 99517413499043) (.fork (leaf 125905692565667) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 88859811120682653817520134) (leaf 96218610196643))) (.fork (.fork (leaf 100616656707747) (leaf 127004935774371)) (.fork (leaf 100617059377319) (leaf 127005875314855)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 101716168335525) (leaf 92919941079177))))) (.fork (.fork (.fork (leaf 101716705222823) (.fork (leaf 97318121824393) (leaf 128105521160359))) (.fork (.fork (leaf 128104447402121) (leaf 97318121808009)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)))) (.fork (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))) (.fork (.fork (leaf 1400875) (leaf 102816082665643)) (.fork (leaf 102815948431523) (leaf 129205167038635))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 103915728511147))) (.fork (.fork (leaf 103915460059301) (leaf 103915460059277)) (.fork (leaf 130304812884139) (leaf 130304812916909)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (.fork (leaf 8707655931444491223180) (leaf 1433647)) (.fork (leaf 61026184060943) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 97318524510375) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622121)) (.fork (leaf 62125695688745) (leaf 35737416622097))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833321))) (.fork (.fork (leaf 132503030800529) (leaf 133602945179827)) (.fork (leaf 133602810945699) (leaf 133603213631667))))) (.fork (.fork (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598867))) (.fork (.fork (leaf 1482805) (leaf 31339638579221)) (.fork (leaf 93091568025196665124454420) (leaf 103916265447589)))) (.fork (.fork (leaf 101716973625493) (.fork (leaf 9002839869819446395028) (leaf 1499191))) (.fork (.fork (leaf 105015642742935) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524279119913) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 94300641405253634983526424) (leaf 101717107974313))))) (.fork (.fork (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 101717107875993))) (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))) (.fork (.fork (leaf 105016045559979) (leaf 103916399583387)) (.fork (leaf 9224227823600260169882) (leaf 1548349))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 68723839311901))) (.fork (.fork (leaf 68723570810909) (leaf 103916399665325)) (.fork (leaf 9298023808193998979228) (leaf 105015911309487)))) (.fork (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))))) (.fork (.fork (.fork (leaf 140200551833759) (.fork (leaf 35737953509409) (leaf 96718788228421268288176160))) (.fork (.fork (leaf 55531042086981) (leaf 97926090784102505085681668)) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 7822338331541218279556))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))) (.fork (.fork (.fork (leaf 44535120453701) (.fork (leaf 57729259987013) (leaf 48933703852103))) (.fork (.fork (leaf 44535120453641) (leaf 48933166964745)) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 44535388921925))) (.fork (.fork (leaf 51132727140427) (leaf 44535388921869)) (.fork (leaf 59929625469003) (leaf 114912724082885))))) (.fork (.fork (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62128917192721)) (.fork (leaf 123709085556937) (leaf 132506252353741))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132506252353681) (leaf 8265082710607389065360)) (.fork (leaf 63228026200147) (leaf 133605092925651)))) (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))))) (.fork (.fork (.fork (leaf 119311307415701) (.fork (leaf 9003002018649834406084) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9003002017000365523092) (leaf 52232775721031)) (.fork (leaf 119311441748167) (leaf 119311441649815)))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 53332287332425))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 104576584825608357357961242)))) (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 1810525) (leaf 51133398294557))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 9298167940976811278492) (leaf 1826911)))) (.fork (.fork (leaf 69825498701915) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 140202833862875) (leaf 123710025195679))))) (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 8265145767599913156766)))) (.fork (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 106390194929471084095537232))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929469984315408416) (leaf 9445746397716005191888))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 133606166782115) (.fork (leaf 133606435217571) (leaf 8634112179769926238370))) (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 131407277777095)))) (.fork (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129454243941) (.fork (leaf 66527500755045) (leaf 66528037642343))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 66527500738633)))) (.fork (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 8855486620552901755048) (leaf 131407546245323))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307900334283) (.fork (leaf 130307900137643) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (leaf 68726792478821) (.fork (leaf 68727060930661) (leaf 68727060930637))) (.fork (.fork (leaf 68726792429645) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 130307900350637) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)))) (.fork (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 62129856929839))) (.fork (.fork (leaf 69826572574823) (leaf 62129856897071)) (.fork (leaf 69826572574767) (leaf 69826438324271))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 132507192090855) (leaf 140203907735787))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485287)))) (.fork (.fork (leaf 9372026984762366017742) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372022478413690945710) (leaf 1974385)) (.fork (leaf 62129856946257) (leaf 62129856913457))))) (.fork (.fork (.fork (leaf 62129856716849) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)))) (.fork (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 8255365235))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718199347)))) (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))))) (.fork (.fork (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 75566940623010503428030642)))) (.fork (.fork (leaf 68727597867123) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 68727329415221) (leaf 64329148571701)) (.fork (leaf 64329148440629) (leaf 136905641320677))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 9298276040562678857908) (leaf 2023543)))) (.fork (.fork (leaf 69827109511283) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (.fork (leaf 136905641238745) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (.fork (leaf 69827243696219) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147)))) (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852675792886373586534460) (leaf 2089087))))) (.fork (.fork (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204310388959)) (.fork (leaf 140203773386943) (leaf 9445881521099734106302)))) (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841377))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (.fork (leaf 70927023808577) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 3187075) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3326223) (leaf 3457297))) (.fork (.fork (leaf 3326231) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408159) (.fork (leaf 3490079) (leaf 3522847))) (.fork (.fork (leaf 3326247) (leaf 3359023)) (.fork (leaf 3457327) (leaf 3391797)))) (.fork (.fork (leaf 3424565) (.fork (leaf 3326265) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))))) (.fork (.fork (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3342663)))) (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3391829)) (.fork (leaf 3424597) (leaf 3359067))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3318163) (.fork (leaf 3375457) (leaf 3408225))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845)))) (.fork (.fork (leaf 3424613) (.fork (leaf 3178857) (leaf 3178861))) (.fork (.fork (leaf 3309933) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3457393))))) (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 3506559) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1105931) (leaf 10200743943)))) (.fork (.fork (leaf 10201653272) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11543085063) (leaf 11543830572))))) (.fork (.fork (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 647175)) (.fork (leaf 1105999) (leaf 14228185172)))) (.fork (.fork (leaf 15033171975) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16643981319))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16644104312) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875)))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912449547))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86871082516496) (.fork (leaf 92368640737296) (leaf 94567664025616))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 13892714512) (leaf 123154966773776)))) (.fork (.fork (leaf 125353990062096) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 92369580261406)) (.fork (leaf 94568603549726) (leaf 95668115193886))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98966650126366) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166)))) (.fork (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 11274936360))))) (.fork (.fork (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 98967589650476) (leaf 11543371820))) (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 98967723868206)) (.fork (leaf 11677589550) (leaf 13892960302)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (leaf 139649654702126))))) (.fork (.fork (.fork (leaf 12080242740) (.fork (leaf 13893009460) (leaf 116560312827956))) (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 136351522422836)))) (.fork (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 14227767375))) (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16107044943) (.fork (leaf 16107823216) (leaf 16643981391))) (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727)))) (.fork (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.sepC 7 (by decide)),⟨(m.upC 7 0 [6, 15, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 18 (by decide)),⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 27, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 37, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [58, 54, 46] (by decide))⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 14 1 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 27 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 4 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 53 0 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 47 0 (by decide)),⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 38 0 55 0 (by decide)),⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,362875617185802,433244361363467,327692318838796,362878838411277,433247582588942,433251877556239,59379802542098,332092513292307,340889143185428,464034445496341,393666775060502,464035519238167,94568470122520,367281180872729,376077273894938,376077810765851,499224186818588,19596021789,23354118174,27649085471,57720213537,62015180834,62015639587,57718050852,62013018149,178140481753127,230917039886376,195734815412265,178140479787050,195732665831467,459649822396460,477242008440877,477244156055599,512428528144432,512430675628081,477242006474802,512426378563635,398961164933269543421546549,58794086454,63089053751,55033827384,63089512505,63086891066,34536232497912903700540,178141555494973,204530908565566,178141553659967,239718501879872,459650896138305,521224621297730,459650894303299,21745864773,25503961159,29798928457,21206896715,56109797453,59867893839,64162861137,55570829395,32174977212080062009428,208931102888021,477245766996054,477245765029975,490439906529368,472846644777049,490439904563290,543216462696539,208932176760924,204533591281757,490441517404254,486042933760095,490440980271200,490440978436193,481642737930338,34536448719079703908451,525629111111780,543221297156197,512434432610406,525628574109799,543222907768936,525628572143721,525630184984682,521231601340523,521231599505516,525629647851629,525629646016622,31947657327,33021399152,33021464689,31947067506,31946543219,31945494644,33020809333,33020285046,33019236471,22281818232,66311590009,67385331834,65774129275,65773604988,65772556413,67385397374,66311000191,66310475904,67384217730,67383169155,60941766788,60940718213,302267762492004626020765830,274910391472263,274909317206152,274909316681865,274909315633290,257312834621579,257308539654284,547622564827277,547622564302990,547622563254415,538822176313488,538822175264913,538817880297618,279308438048915,279307900653716,279307900129429,560817778692246,547623101763735,547623101239448,547623100190873,560817241297050,560817240772763,560817239724188,543220758712477,543216463745182,279309511921823,274910928015520,274910927491233,279308974002338,560818315169955,560818314645668,560818313597093,552017925607590,552013630640295,35421892403824187412650,295012731564574974149791916,23909610725211147210927,4026765489,6174249138,10469216435,36780085429,38390698167,40538181817,44833149115,3490025661,4026896575,7248122049,37853958339,38390829253,41612054727,45907022025,402469848453322,398071264547019,411266478346444,402469311058125,402469310533838,411265403556047,391704363136410020340699344,31289353326164871090385,33650536567599693697234,394124871286943072905269459,33945864629959086248148,200133935993045,472847183614166,481643276636375,468448598135000,472846644646105,481642737668314,508035851194587,516831944216796,503637265715421,508035312226526,516831405248735,37635807919851809476833,2079965361398734984301899256035,111947714788,110876397798,20203726429766389912307142815322348,295012141304800008190693613,461828554846805744978694383,473913975381508598435877104,2476177510334555939557612818673,494455678061052546466844915,2297839181240535331792960917748,2060145022143449308805405741301,2139382855178826834701491671286,113021456631,116241895672,116243075321,301056917940763964056211707,291385511383846930658562301,36750364204313750999295,20771653705709708026163038458679552,461828554846805749273661698,295010370147117758516138244,278084965896596592349352198,291386101679666085457367304,113023684874,2436495720376259463441191375115,297423793991242605182685452,308311653576219430940381454,28042366043830084112656,229723062631056051436032273,301057360662582140735721749,102284431638,2466273990020326973536880857368,110337495321,102285480219,696981374102783342633197795423551758405917,301050571450086497807700254,308304126367774272855937311,2525627403204806843238224007456,2198811231504886504404969623841,113022505250,2535609513438380717716632736035,37783417958417406103845,309521760131528172886528294,3783299521305122794240196153639,20203548093857361500525246817014060,308303240906006947791933743,470287788290532664729211185,105505984818,20771653705709708188292620749050165,309522645683378482124132662,301055294375075096216506681,20771653687573164220604610439745852,1121696972879479797572253746692960312824130,27009186215327559356739,309521760077484981921517893,170161387157184808187556202357419348299,102823268684,461828407236833154376339790,309522645521242297663721813,10304702164991478401066422056653142,111948763479,28883300220580992939598538756723033,301056475002715806500065627,309522645683343297752043868,20771653702081897369456455469699427,37783526058004213338469,102286004583,3773395998924588214412358717800,111950074217,3793203041324257920268678074731,2535602259293131203978389131628,37634727005355653271917,114095001966,2228539926482603772240298643823,1881880445346907620353327534448,2377066125382031045289468236148,2466266734841771506305476989304,302259054529800367040696697,2535609513438380752900200042875,34536232493505190302077,297430878405763610013012350,309522645665335495506235778,2535609513438380695724521132420,2436495720376259463441191571845,2466273982050450724810612576646,36749283289814641971593,309522645611292299977789835,308303240906033336071000460,37634654943360616010126,2535609513438380711117683921295,309521760131528172617109905,37192671561568915329427,3763492480381408740881655828884,302266581756288516842918293,37192960000856571285912,37488324078818037895581,37193104116044647141794,244588337076039802588686110225809772965,2357267558304590876233798455718,36749967911737675616679,309521759915355386745229737,301058836456195225305223598,301058836456188620449812911,14273604063897564252363845242420266436094759354,2050257219636123056418768327099,16795707143259119951945393174516158,20203330220038257389592179005886911,4594126867935236547,3773395991840173693417729036740,696981374102783336584288512231768742433221,93547345568133886064455148814612925352559755825656,30551177281039104840186,309521760131547963826409979,2535602259293131199580342620668,18012829986470654568919876942696959]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 28908533768008126872146524642417342724121768414519724558237867662581757369447057519006770278668157684384649170637551817789124057677800317893101225565684206679706824274174794935892482411436163080983373846535174536329829814388856384629805476050827059424887060455590160890783287466043841533827987996365869856602318816832018557781762606112505362484396775768958029737423800419299669308497853555062102648635625987557919772093543300701766822558569061642839349383343932151838368228675778207075265978760615331385910727090229336590346110003380173397325460526889047356264032023359556761932547373258238991289152795332151993265299327982125791313069754399468563360973453270274935786815821522337635763181466925804280140640566728896250235547201163728673097988130717736917301288365660278933050374237402552604072188637869074633538868435804957969601645438807752326471476766278064395458217753438801878450689960111074981991321409614463859674319968448589451372175384512397368553894463839186449805226075531820236253826381535855411245074297779058533716652933832541399213356076525411246918958889868740856701925668603853269539259066304249079313020790721233503651444874997974337261009889498800938904242336750893313227154943996669900707876338351881893460730656317538027640943463717236335102067937770520345660852852463194220025793729353588465385489014273184524757647103417519715072870020016756320420776740335288049517398625555569890455221191916325681917620335571386385644408168283671375916087295595549672586689405923012938618321984184270043539155375099460332994599684171248668574382734209497086632846030700475526148332451038135903683399201246310691459949616955081712205489835642324829697785486758734053283953911719072215146249958520710753657866411603491962889614190589267662204107062267222937204968269450618012641420917767872722162642354160697214372285956442148327327638286091743449750654490309619944482015388005963114024597456100114988372268800090743469095771081496878040253209239984640595697648838580616976934494964030573961448167329980190867819516976803105926887757214071332693017154886963666562911097774651443053869295633697389692471772835233984100100859245794830658215805777801387892179883299262514294783465282473100668093447979619876069965299600208333586435831736009583676899440666670451851200296516964697846586357966542327579540111858500770964344655822390475516291284959822461353203995781153032262826996302743375856410877290962780758128653142228450326507748312819299068265904133733892764669855993660933971942157127449723900877280253642443992504601839560101359870691958866251051247548061440643861011733902203030437400469658156454541707703500063426903580443136699829124776380993883719285884665003161738778679253008402773135616042040733925965228028973959547113570278354300669297701218925619217930624660224027615734633318769680471235213014410425615315673072878766685131524514082707370551446604289644367014531650785862760205550995660580705102546099441646392715893810987139853698827937505509501065436830823932139532781202265622206665195574788070845500510056518524513871111155095732177331221683823993634746625166702650059048869349562816569908673403433415983682549948400571188382901857285880160787311568199625785110658538348881358988159173809100863999153898898645005975510006061408548204637122349226935819487428454602601666483957397134196591167553144068522477402069731946842015243782526480467731806272889672774598885107995597480992462315313326042091274213153922769562697957595940396515510400772132872063409500491448308754244736686147726332301663521637310201412739687443375364506947229362177951294304100914595331003161532327675991991433960230135300087345967244581065126886803061854730770788778535971949351961430664970169861162212206509663802201275481346838725482070869853535231154875068824621100647883291592394214822183236945138150892515893549000369275765366820910166102452444389097694729100357912660119591190304462176229182411422496638786981556875666260801398228748236654960156841218264432842830290430133912784713777756387483017256525955230486406988811533228606613198321127048783856642)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [115170382340,297423351269384840449135111,461828554846790351815905801,30992789678531565930422283925426698,30992789678531565876414272769593867,30992789678531565930457468298039820,30830530399284500837729454481379853,297423793991242607867564640,70457359891139638563532955323616924259,110873776741,696982703574227489305465605738508566008489,24502240263406274219370601326875307,3783299521304960605271392490156,114097164973,115168154288,696981374102783355927101626065835537732273,2436488466673677722497690833586,2535602259293131190784249074355,303466651661380148934578868,28558900523671824005096054492926647,3763492480676610742045980365496,3773352469772257303686535320250,3367345621852282965716307153595,301050571432061101766021821,2436488466673677724694029636286,3763492480381408725488492253889,25962752021863695313034906650448579,3763492480381408776077034001092,36749337333016075899591,766339854269650261313098105866063543277480676982428362,114094019275,110873252556,109799772877,461828554846790343225610959,2416716485041508486718147039952,1328613907380509462449221802106374469063377,36749283289818937463509,67797605706496000835523644320311874266,231612009632372704870247618087990539750758975594293849707527747054312228819677,34831632655246777520863,696981373615926283982748220930853237166817,111949288162,285340734711801393967174372,301057360662648111433388773,304682956502802060767793900,3783299521304906568672933286637,26043881735241000870702729293337332,85080896283817780883480220993607144181,696981374102783361978372380764608531010296,116241961721,2436495720376259463439580762874,23909826915584906826492,295011108088938300936131327,33649779844097590301441,35420667275173707649795,36601258895891119215365,20284846164662158320711406885868296,163513542920994511764422228051204248329,23909718829193849737995,33059484033738884518669,32321614270791040504591,25962752021863695313034906650055440,3793203041324257852086071235345,297431911243254763545629458,2436488466673677744489534001939,37191554706249824998165,34240472037204135482135,3793203037191682791817545257754,3773395996563116707419159270171,37486702611429177889565,470287197922664710911759135,459410703171527897864082209,3451287890565313698376331945957212179636333461511309616679069231780642,28558900523671824005096054224491299,3451291182176858470886154375746048974201255603552392172050363282527013,3451291182176883005782046497873559493077626380346784476172723392779046,3451291182177275372536841518902619636780061926818805402629619147772711,3451291182177275372536839824029649665287894653600846522227410781246248,3451291182177250837640947701902139146411523876806454218105050670994217,3451287888757729128840377978650830893198770007551418460271134720824106,421299791328824522250952937306392779522465693293072333765845357355,421300394004150905333868930743378064761656479932894480177971499820,421299790862847103701065352622631405433037404201375214077045805869,3451287885543460673567604101410816536306176529252950426650861661754158,3451287888958449249829205864945404259348083186877438055901453911757615,3451287890565387294088196140487366351689245789399641049684246747058992,28272950399513862326547134089907637955162298527647574152072853125914858289,3451287885543117352657159941024237635622310617892307697483850416296754,3451287886748517072216108523647756968219838866599094311686122666627891,28272950399510848876283592965934379691581336023437818104744605572509111092,1897365576944600795391446437705438895277517531043690145403287436663394609168028469,28272950399513058882038944014780491304803309543823720090503755107123761974,28272950399513862326574069564949831133724025236557116301146073386642740023,3451287890565583441536767168425796662590554886077317400328695037465400,3451287888958449204923837173319383759563749471571907160779946311193403,3451287890565313698384004963368562307528633204515276788387269774840637,3763492480381408751883483222847,30108185147923100734272,32173968282603196322625,33945143970446965805890,34535439789602838221635,31583672463447323906884,29517529023204852634437,29517817253581004346182,36750039967126250623815,36750112020318482076488,336094070185619924984599369,355439244482730615270085450,253902021312832249476518733,297422908529495076428682062,308303240906033340366492495,279289906697023172663087952,297423793973223807016080210,1257898213499540007081870234451,3763491271455481050856539722580,3783298311641415378067089462101,493256788495342665231176534,493257378863210619048629079,4090301392622498481251604566873,115168219994,113023030107,475123491568991181428036445,489630601404366731524510559,109799248736,109798986593,109800362850,421299790960938792399396891645174457960517023901966466164789777251,421299790960938792399396891645174457960507352495409549131392127844,421299790960938792399396891645174457960490427533934944322946241381,421299790960938792399396891645174458029842875027767376188315439974,421299790960938792399396891645174457960500098940491861356343890791,421299790960938792399396891645174458109071037542031713781859390312,3451287887552010587335859336357269161559676685275783934580689344566123,3451287890364544525556113570382446625110913728592127526324555974873964,421299790960938792399396891645174458118974557856314755981052384109,3451287887552010587335859336357269159612525749243966441695360236393326,30255578934535570723695,34682797512225863111536,4863953572553266035,51428197013063352199767061533849156651673841730503695190102902,51428197013063352199767050899862812253273873740149244621132665,37783417951811477476219,301056326636048318546350973,28272950401158764429278195481433300047735634602685619784889576954744705921,2416677798529620899475105158019,3451287886748100170571634368098037798194322079579080215779599029539716,3451287879114874726158268564176492521978867733443945678631493308421000,24795342688717003559822,166173459780896683451945461498086232975,291385954105665107338072976,295012731618624756815860628,3451287883132293402579478425254721782920790784841840686399108097676182,3819512132756706200,421299790960896883839812612641107638986167057042586191256817144733,308312981777792936201655198,183777976401605026627982240,302267467019816075650634658,27156778182317086839716,421299789931014981220491757198915005841842671789681712406450836392,308312981921943310526550953,3724005336778040008708385936298,2436525944407211570107343934379,388084079814264776556417964,2436488466673677744489534297007,3451287890565313722330709291035406622296009188571574065449724491502513,15543218857899798142890695100910541270195146581773687183642915629987056330189904450486,160190797717480926928280161294508757946,218840368692951995351569340,3763492480676610673863373525950,2387020430027524740010880537536,10304702164988673919436088834692034,307092543226093552830649283,244588337076039802588686110220977738692,279289906678997778231399366,28272950305709053756688538269986282736405424700716369859627724406107575241,421299789931014981220491800766356409547407497148625111985064678348,163513705180270131314024230653755331533,32173968282603196486606,34535493832798366831567,36306615475246240863185,304674690433802034132423634,37783526057994817868755,4040787420632753455921579234261,2287986436843855914930518725590,4090308651047897095822404162519,3451287887351413080950231480890486733012849249261952567693333725352921,28272950368245458891742280970456336269082935673354653603187232348912391130,1822468997229237788991648175067,2297837972314715717163786212318,231612009564967901286547594375450767810754155920283267110573437883460858319839,45677323562231731524274072920384882694458347557856,231612009564959671554294737275089926759840039503262732647644978514103152579553,3451287883534224082053653817014120260544451339276283661113989782213602,166172485690398457189837095243128574947,2357267558304572857436169507813,2297896001934901052658784932838,3451287888154759488473603718374377921368948608209694181046962078258151,295012731672674566862410728,231612009254872558620594059122583820424968501984836243403072307411428490253291,3451287879114874726158268028942274204361893924111026581394697260798958,1350403944430539332438731522341208832807921,256315592694814884812985330,28272950386347013554754548920378310541085634077612712522854596173252957171,51428197177690915981262753957878131401413606072258009832002549,2436495720228595419067758449654,27009258248725089686520,297428959638095568348845051,2347399097134422739435815670782,1897365581803955947429129202418220025314984809946258122253351801754991893792330751]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 19112531789744919917136642748594642445275009730183773064149543969855793083360352328369573102819878462400790537455079704912985796937272745793832911425312787147674722768687027930710932287529811120516648177932034533780813237009429074119615586091408243096595174124713749426383666562276922309513793422994422456171292899096568533316727676062218933505761391935664061540647074329855980663668123341029573704244645871701085527380236214933575294261188326505854619314869174537252329672683714300866927902154561743634372716035202895844307647710639484911653111683109456926894985265306662551444226397123291430438459958479377298351338542117768139196463583369394415426235725958636953108297369177000181087974213351649011100734650683670802064344816713051077886865702426823532359120361190779316082953564389153222962880481847294476135138265416731114751158580709247530039019126497251632541711743609195218508430502040766194834107613081266255538209814627196347098183889470792059810157532955453308238896293435398585430941066977091292045545179870553428023433657404640123428276306049901400499868807401248390880001449674421909024730822374712879072344140363973732629647787837202970053662860751491802712419408811785866658607235653656086217125302801007954076019553311643026727542283266039210302839474875794758877441888315111355655663200691318870763023873979037713091530434866758315362703961404987941893340216798290904650501782357956898164172365250375950946252522699901370599126029675749462000199034726997532001012618248825081035923508689985760601402140023575810341317922784084931916848214610919497179783850370775739459206642867830074188612582336927894036721809784333972838181429503616086074776095584524710591003779398422983269307544368467809589009618227332168238701771216629874760055934509488661184508884452353831718794017058398987534605781806964870668927570752777213888141731874797276010677920526327387184367530454551993974652688775046193924083662108220766902829056329933862138606789527812453493818264479114837250881186985843861987985947553361638864848052911815120824060596564845542178074862781640404351673209506382766673369867877704465862052820443154008847574428346380794675849449260214644034883057547205906658912384458227163839448457803870439257426333595820673797421072489228641790799840471819272425916266927994220778713996488766000878695887973849426194143443622914824542968917385922099362873516721062501437247641406980896097990283195880081424745645538780876750065754942525193141279246309266346456359503256799193801737959761946442607653545836753944343788217346271097719653558003790476310915544808594744170097632097770861844646572165396351019653338738115983925500134647155754605110369026837467393144321593065311515957841332445697680810876489191211249587492245670396462980421875384249641412312701407793763327736091346496876834046131260104536562046027169058082980262881514540066069084598315338161237784309954582447670455591830322334784166289732552636276927883349053951406448257732441245637880862103053434755684234589309600176812814981558579137515256356958776930276429733772923549170391462829143280234173551849273850496904323164292295113473227508763579409279947055173801734692517853312803760264146935531679165267618895362010585945815978146076238849663082502501898277155821626242780064200093652054952459726600749425395863830101881458719865998705132257678532822069398866180690363982717581763253519348344935735078389745650791907818306518320968044500356794995935195296904759926829748934141469543175605155360877393808726659860456675252291723081784706591807776408921114135542141890669208856988279924753815801940922122777619743762710599750860692136548171146866582523364158146794311197914213961963128888614480284602074537519103484926290077322591805274721693155351881478173207774118971090025495884470220226960)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [231612009497553216238882847426007142521898978059244513354929563451764312544257,2535609511666376301565629469701,35420775183421598569479,290167877673881098922628105,231612009686292598003362772316933466573666606118852238714064166364719329743885,207956493658659112690783246,34535439789602837730319,285340734711810198651147280,259947093583189105867265042,2297859734160186512993977930771,231612230569109309677327072723865107711686644711571714002475522223369127629846,290175255524937218701300759,304684728399169195787818009,309518217960358043091506203,301058541308287839143498784,229723062631075845329589281,3451287879114874726158268831785434904346345431872564950425025519719461,2436487257009826217531498337319,28272950399513862547154652226765007681310391432251114558653249092391441450,28272950399513862154835793765097459941574607196781914381967205668035138607,3451287885543460673566507975182818359117523765628413214386119712347184,640636996797645197326202251177826868691018534686444340586813319063567056853038297790904757889638003971129,309521760167550372834743355,3423140386208715837,304682366206947704148235327,3763488853161210035830299432003,3451287886748713243617960770436383542563900255786388007315161559766084,3451287890565583465490048387275992926033307178586934745313285640197190,28272950399511652418865508422634810420005697202444093495620606503485871176,304676020545159103629890634,309520579431849648767407179,493260478438632557954405453,3763492480381408725489834431567,3525804365175551058874964513874,34535439789602838320211,231612009672820853598939185095130883826500151318703991555193224574507242394708,309521760167585557207356501,28272950399514464756602390886450788177359235132757860208089874215348376664,33059303711606328693850,301058836456188616423281755,36749337333015270102113,2466267935355065087440246281315,4080405121582948001592711844964,3451287890363514601744934665291556508624675219875730877834085081715814,3423138174298002535,3451287879114874726158268028925939985405524239675388013072341200180329,217632328424945755207799915,3763492480381156539303864472684,2535609513438380717724418380910,297423351251352848142472303,2535602259293131206177143952496,309521760131583148199023730,1897365583239748432682911661410020217146677944971204044235983907384740022926087284,203121970107112593835693178,11151712112846314364934975364545932863846323325,309521760131563356989199491,36306507388855183971461,297428369414349415783273610,2436557382677474330519436203147,3819512132757787788,297423794045288006176937102,2476149696628070683185024570512,28272950399513861345669167990963753070371769160595048566591242923647341720,20203657036208629072258328350299292,231612009672820853598816486676638739898775469005533026247149845358698510062753,2228552017807249618943145874594,272040631477986096472167590,31288416254140858668199,2466202654393805274084086125737,3451287890565387249182827448861345851904912074094110154562739146495147,2377054043947056028433671001262,281713809660803582755345584,25533266393684369478837,2228552016921805903403476587703,164841797301674357781497504141376492731,256318840042486368486102204,1897365581141334378243699861237522690010705676699126342041797692565867601823962302,257528356446190115056555199,28272950386348821090293214705580530509676272452344759636497599457072682177,15543218850661909047641543573099573733216990201552409494455636705398448851624311821510,24501794604991983818438259325310152,307094167260240339969447113,149555675508627120747522684244203803854,217629079942488143663764689,2535602259293131190783443768530,256314707251099346485908691,33060384707474399073493,226094366260204621716722904,127330048883916956963103687534839027210655902766108273858486806256746646196883373899551963,223678285904736399758464221,304677201389016578637829342,3644650234838800546445638767840,2060175245436675758910058468580,36601078573765005841638,243021246520722781740602600,4090301392622498481252409873641,475123491568997776618755307,299838988722604984925295853,20284826335851861729320266833138926,37634654943364911502575,5709682301696517132684382637595283649372755191,37192960029470452225273,28272950399511451747769405279684141552588996722077799790579005510210458876,2297888753102746234897924625661,421299791108121216200301822164686767386006749499947512519482840381,33945143977044304172387,304682366351142062699189621,3451292827682053379071731472494477476164082841719071818017761110431126,51428270752457269326569710070204601211655781078566192269923762,4017553956854797751,6277865082084928121717086956485936495125445737638886544850,37488324131594596029910,307104349916928658944431576,51428197013063352199767064856756649058350111091735154928817625,4594082886394811866,3927605124642084315,421299790936454786359662035506993163446531782960199059773110261213,37783417916627104863710,37783417958408547636703,3451292827681857201697087543159145621618453671549707072668462987777505,28272950394576746199981398691400408560800307956990983274726067305186235874,295004614078322860752016867,272040041236183747312162276,309522645611327484350404069,308312390563164690628416998,259946208121428378947196393,279289021235282238562309610,291384329711228145885451757,421299791328815557765284958880618247670645989382673197143929296366,2535609513437822187798076265967,28272950318873692890602531180826168191007857069354554448772698291791894002,3783298311641415384663353431539,231612009672804395540259027409778264815979113016163730911767405196947873502708,29856964834787577992600495460947445,10304553583165017636569135665092086,1897365583239559688369855837491982770407308819856771931534803816528201432792208887,29856964834787577992600490628912632,231612009443608640336221749746040787875462217692291144444526082951269279766009,19960169089388443691848181800867322,2227044420476902056935878351458190743508475,680641838234351290371258127511000225191422,2060175245436513613930310342143]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9971883925491887722229961224535547319297998863306983314017236413189777341106732723343822505633232983421693237353332374401637429093001329182439592091985032700882750135572217276165475468053838569634874596423808525980748920530162261510928586823391635409983356595214288413791424395993196494006811569054388898890293393945875411731452189512963738842909381987452683768206161365149924609445259699644246845249751519369175953389895961422623834030639016335893590695781545007668115237931169788976923824838713490188670156939415082247952957898818552387205122744402936954690909386262240801454380777201878108734939585121773364694935023593282876573731586954092412457340716366499152659723543619622530460971833434731532025786785696519357550599403706272170890432480029978270558047337196931794674901578108205111892770166440074164991550448433781062119039182226936330356095434130136770549707457501972938357252162428233750106785187110648792256879646697215992645837561797224401053382774803719528797783713152560913169398855032309793429656882061744368367442530043111581221075429021621322703700173845894627552287456325261248938991472888789362003845249642247715495366096812078431462868418740803550678894212968870547563599204053295544952435402051987326200220454874758133994522758107937024341142589927192122447055533046104583729421776814026860898182594510988911001448250187084707994123644895381669501950700531280554012572996852691521846110446787028590286431758776693887520334621369287579831869932933518498757217153880992116931247524739110372607393393470304822650067434641822163948383823186477207562445124832244293473249515328355981766793211102592352768584210161504303514995772201809892180229506036788200141638745424224708793060825555882670943806235218792451814569268217996966933233415041085552841196384842433936196401104386008379243985882426218888914794735137527712120417206860045882185976252542327860707775833393844501861209978367870736910370237298252665816366867568246262548965659602488620497415693991270695349262826461809828803517218393310275091117638738056015521934142254005399132726642291052729227480082711497810553160576458986863430396062252104638919055079503686544129333071947319642496168963283263183562137311930495219699962626089232505177461312519783888741090225043418776415732951518830840187223635165733774985467982657200932403531838028357505823080541623048574766166884618024359322630254985931317933257161135207714502229505145015726060881960636097027071311769896700060669042013142469948877965942048674860108235401655001804302344514687734694279249607914594670203471091446015703732102302479214327908203491459107037823426210199703004032052442503971701816135831896741719496469025783938738772900460650135415430572407090225911104455463688546672487580674370836168017459792855710060283660623865510254455357830302704838235414364950595687072710438710597696232092688206874288685140219398190440522980401715206413093938955148640715198386540205494740908769529660444717625517737376794179846523406095175793616235293841974596548228733190270531386436490293828674647093256940021389396154188525312974598756691936870690566980297620162317164619528116776808625591161857508501632485815369497749343807156269002732521190372617443938526851465110107765441540794236929741125281879123328196312961807305822836899125381399216275498792647763401779675948753068025758779593254256123045180972330885335126738730053439669040806019401065424500923919140847854384230475062826770826604413385134703311819292521427518971287961896)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2228535090779325331316591236608,1897365583239519222117563908461040512027232118087401726256253303532408558765118980,1743228743095197694121862141556,37488324114002409985661,37488252056408372057726,461847149182795861154797184,1897365583239316987961361924101819728815137411731178523228389668998461968631109249,3451287886547895018966351771766062912090821895453784811872491548874370,290167582453918325531874948,307104350925728376260302470,2228535090779487476296339363463,3451287885743567724500337623081190909948153998654730937222716998817416,309521759915322405422929545,231612009524452278634761784167140588908790806465142776600420729152197127739018,299839283726515924628969100,299849023607386843272222350,307102578525087812459992721,308312981921837736203884178,35420883443539787683478,1822460533715320677875035838104,421299790936415866205550688866668990493850829573976792645246031513,231612009241372838629680069318849956210147490780162424661904149891504017413787,308311653576219420471170717,309522645611314299606603422,680641838234351290371258073467804696745631,36601583168240442185378,2535609513438380704520614155939,285340734711847580704872100,36602663981590121453222,309522645611292308568741543,217632032502421442363004584,3724005349912247896576760616617,231612009672804395942067098260487396366670836758757596383131853120510895232682,3367308141019678070733075486381,37634727007558166058670,36601582976923270944432,299838396859524362634794673,36601583203424814274227,33059411971728812840632,307100808070002313457342138,270825949751560991858005694,35420883496316345816768,163512407106055497606972960848680130241,26566049797667009369794,20203696714369596246749858442811077,308312981777786339131889350,309521760077484977357625033,2535609513438380717723344639743,28272950399513862326574077968718061148636572110302323366752474984294029057,28272950399511651805858311879290205152201408526786073311932310444619765511,16949938528912557566760520295508878877092910856,297422760703314519340652301,2466199027616472814692344633102,17526131376891973987564163433010959,231612009672820851188532082788781231469286895033201638936517242836119813265207,3451287890565558930587579373965130457508004391260464326021929642137512,1355845140529606680952472286009100484777899,279289021235262444668557233,421300394004156906624967220763486020039560880630399299360035608506,421299791328767649376104027187347284315456587000803862262676625388,696981373372557189079511717144487114217454,27894846112415097395183,1871991434059227779368485230576,421299791328815539861756086214171307178566379743020260642244630520,23071090460763771737592221251291712868832966051083312109139888547592278003605244844031]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 108185516145121186884397098341483030345369744711689440502084589130352517575553383965434531977365788571738787690867961168055585025475139385382575133354626130459285098184878629235057115104252786758359336460981109095727853956597735990724166243390096065993922032058101364732095964218687339758216335758177789812308231891565898968033746986124333165299083057281236571415592745692477465598370852859549131924393838591583749481628409843837364865128457064612788404624536972114536094529598998360609413412120487364032977715307767755788036232492357126289957066859730314533856644646937584585121107451168860583712536223002183946895077772397714322606749348402626966447390603346087093884159850232534169471670787918078401996480138585268034166621470598505024837701440749603883700176849593002029002116281959827544493597735020446134571617470424342912067865888779553593460353716663389619149177821775205899872726293744678688306096019785120140269519345911062383131778947039899067348075734863697947837636052568776977770603434316126177633228393124530176033271048797811931338845535821340258431028541896425480133441059934778171101809019276078141642035240769830423841117425214263833607352129873279601336579111039970412971698088652846568962575166512112858586655177153158760542904238030389413066228397339506813976242601657458523569559206876048814258169883125071809281828886478569074542015693977292820718342106344318517076359175103754316021709155162391490026949704332054669696801457374226159188619386807078678179889069507211332795995175036276194372835311162007451363087940786466210512266310538789488748684330566857848429758974392340043407963271125918069448079226198543696341633620941903543046478798118735484179445654668880498385121731167363713316643575071709332419233308466873471232998330370557321306911327155631121331281384889077180532540689292912330583320218819715640288365508698699729191123167559301177234901356490249451094931114356498823149202727287816887511139241028763156899149090292739017916294379474985471329742606383508911206978224825555330776588633372805662591722403599780740823438993549967257962610564149344859626891877428520936450353941415108654047450108214690392566857068355667607092250770549502818381565139907802311329575596307328981312073269122014959585877782703210369896150473992777163619595743078976644581514843126842780035418232963446524519040216683452555142290752822419908474863901803605193531834888329359917779818903737999375506649128456806403704631548037253030594517405470164782713640701384685727036768795242112020554288914122501770229893791290202845719128868791776626795664841104634908880254948296223897417271809274468389552389386942774825001880399408623132440534975350892057559852748245799237912343207935938818214701940466700979598822061023103017533540465106348024397052974088528787324172265330173883627880097370921455947789059374399923020140073117393934818910070346818874617235015449661800151930297556393063118494826594406860538237722500215479308025119067095295383552801802084330864044246358906814106306155636086112850739986493859307453516630635799952823394388777794855112290390124514251768707328592873802125590924376)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1339504275514120314093336072836346551310359,30830500685095895032000235791357976,309521760077504764539869210,3451287890565583342761544295601295464662367304508996726839945926187037,2535602259293131190792571590687,231612009672792873793647938044560609378324233164886776268075343199041271797792,51428270752460557705253704601770559502529392715360418118146081,28272950399511652418865508788099444521568432931942334798897873171147298853,233954512971094263882655052930997032998,304675872088281061843179559,231612009672820853598914665166477029604766417766269586608255324748552304760874,461828554846766162560096300,309521759915375181712627758,494463352555136346871109679,36601366995458328401972,24795018356958080571447,301049538324314381729175608,299840169602456078488606777,3050387024349236269293706844219,3783299521305122741461758974013,295010370147117773816502335,19797969284462789789188843414657088,191031531319292801675958337,270822702007711306288633922,2456268905473147156973986551875,5500250419888661533093291569422054062756947438133743124546469183264836,5459810499887935573401291046791524616746491721499932265824813767891013,5244130926550730455043954926095367571357394566119607685975984885897286,45058051439727915279100244536705570343233094487466902766121224780053911625,5298050819885031734633288956269406832704698557063150942762385462433866,1897365576944587312126299616473380604969402489443528752207690613645889891909965899,24832375217333291604254471512702972623082349776563711508090629062374520045409900107852,15543218806330059260938646458664879356038463133132380469526742019211698713915763660878,56377825827973983311951,218841106670827722264287313,231612008904368568374792502517130170451659369185094990225419416084174315722837,32911838045551578388566,28558900526089675608296524681812056,5709682301696517112872505862614483629014390875,297423351251339651318585436,33059159596418252839009,28272950399513861345672161877201629902173473843889124030343879850724333671,2466273990020326920764349257832,1822460534305670535827316447337,2386991416988733892787251746924,309522645683327902709422192,28272950305709053756688538270476969922134868915681662583090399386505484405,162184315222353895374032518914072778870,1822468996195931855299094812791,2228504864239363815856425670776,231612009564928400338399628821676668109170101751181980592756680363387778930810,149552754534597584625291024229341829246,2129479336930903436314551294095,127330048824622358918279524950831708022513583731150014327409739603664180206651034699733138,1742414550713196963049249834120409433249940,2466234084398918037122417465494,27156904261108635736223,15543218806330059260938646458615869438688947622499790606218602409354199903557667461287,1897365576944587312126501145991500325616091823717654673028317493022868225680906411,2297839180797813474023931680940,15543218857894055310222194991322011620418660597294018839707230630346482169115568937137,309521760167576760308504754,696981374102595161235836397127579852609715,252580904543996712395385896879654738103,297428959638095574791592120,1897365583239748381664234713425211607807041208731277417522500287511968751016646844,37635645818847963879615,20284281595087207337036288879302848,3763492480381408787072150280391,15543218857900018459510679557266665871668058093439778690754024082582143607024649148618,270825949157147413696125140,304685908125993219816986843,2525697520754500281352064899293,304675872592813963555412191,304675872881044339707123937,26566338219360332323043,304674101705382887438457061,3451292827681832684748070018230427326361175946556683817801853168425299,3644649027684030510063299107158,1043087760457047697868163352000999130323229215937314872858968427169076873703718474757297838425,231612009686211958637665622934046107144445647279507509484656960035359055321434,15543218806330169715846729418721874414884350945914140670637625115816879534103088503132,15543218857894055323705459936638290389723069076928239776474403832511297284932058913117,15543218857898251909008605520708765721840404356662883313809249883823880679211771271520,15543218857894055323705459936638290389723069066035880721586297970599507705535027485033,10304702155319186526508251350571373,231612009497558160185256341783272442959127305125142964455588727583511912814961,307092691448566669349493107,15416453767772203485967539201743223,209168962190062738281339256,1897365583239020425257014152421666307339241830679716769589150441429068837544696213,231612009551484628105085375457270436055979444517673415760572781841530005395899,3451287890565657016288505497359443743625320117006759329561986382862780,231612009551484628105085375457270436055979444517782412512912048746479183894974,29858014610360514683863530969995744,2831217935271476087941829090266533215623206294230946806551155669119739581382433259,1897365582245762073436859395745959777947460806287413587322357873045627953310767596,299840169602456078488574445,307103759549054094099126767,252571818856393613757007678943158770166,307091953344616543834380792,38483145924897546622624572891108708372934513960926849707173287824424184975764554659619513760221171291967215016447]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 661382075522866598721725855504779621008791565431247927545413581893865889364514565233481403091510506565463834464446856801842887077207140377502137554026529817782625827964160591453825481804492527629210523030614505969871159511897232607174941667149682860640534823028904249473329332673242096065734139367952985001382376012807129466215677438373844481738369409361408831105961438476741851043482374359977058762888037174875434121128042403632563509948061423795690600182726069364132913426957186425611486204148421257836174818314922297801762035621362279641784699969346151843831976793795491211806418289006675098225597576279347884077168422891419260124693534636000124999783106540986000081667495969438545139321571523141494509536895998907090984926069366629229007396770384156072182225773702993821902439438403665617094963233806415284228909620461469612472602310902317464408775110096905649325040007452068797433097902390712533204957862265859925833315413387903833302489617235650742087697198175881794891389510467513663839558748656415442684349893750356339955705783339961809219469875518469174802945544442082124223867987547516525473649315686537718830723770233998844237257531466416561357335437956608737216166577884001041102564568837684711152951759970779983556645639204041023676702603151617860341842537326963953076545415139854504283650274936873954295149608206942067121974776390910862113277020851816156291401691860281694834502626697938601758619693824616210413829828251016276354412210955723578625366748131139593533087702587530169638619581308455382733871121134724890723572459280819376430627177353551000008053670986424162009340768362327083426824572999714158473776562534661802683990876659540712871362103860570030916996045942202048701114836600483477060910688072402666904907925650223213570238714951591540022266561295490898248151504592160087552594618169045358487913539822746795130139811846517292795254776560675458793870736758337494737102351724105923231327828315408164803683239619065974825084380178568660069215978672457167145982208625932902390967776222149902440487736424364256627463246680880592560801555350534372452488893892117569153356573515129053569666747981585686655878975624615229555681650949030678498491456988773695976105664427638131701010122043569256403414292535472939132934525792725077663500842902475961844447546351726568382930662849409590111268980559535929959339659668350618956675250288061228432392560450821227804465998481777803367061432373862151981009815161061223815561361573194370880668660296193368754746127666439724707293615018637380027004417684686479713049723630410680138276103032890056776411642297835426678832447663997546974017437383673153281651278123798862855667249261408691496650221409824713516460954425316729823619753091028335340598967126746802787197295138326680600043450286641861392907138574105265827960310169959525493976502883791017260310268370598955904818259321940931303282420240586192011186659935990588723796092999209475403471273714433425953033644902674674336498881327121204540161108115725954364152265434879447763308577095104557973864868447832668564367064490022398130910580774610844151450771839927998440695046498009622399340978063732530508389452799139648690543442406618645795366205067808741945949818322842693973511419563179952864965603826456611939962985681832318271215576358944734144874711895057351280887216262672742396070986700)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28558900523671824005078462306884147,3451287879114874726158268519613119732593670574279264811552535223212645,31436548934595548846859,85080734143368687593267697174912047952,30992789678531565876379096182627187,3451287879114874726158268831785434904833261992643077729311459650739061,252571494337902819915676777259990653827,51428197144763283958382148324556645023450110272158292830493575,37191878787283049945992,4107678717906164618,231612009564964608871362226094108600553406611211255756455402693105724332874643,252573928583635181723568270829062888340,3783299521305122723869572930454,28272950401148920732136916862066196968596287736413282106710497587947805593,8544974905313249575356597350689441402874605114199618956689665467187444985681589467878407922719645,257528356446190115055901598,3451287879114874726158268519613119732350182623832301936060772490582943,20122586818915908034979266218957728,15543218840709811347897086180940294188808400542146049206356283254225695131989923765153,302259054529800367040469922,297422760919513692418055076,37783526016212301487014,51428197183674303595292489710881772155015420771712773307407271,2109697680940103650995024862120,51428197093879642953069432324377153887600000659817345414241193,31731696813386354170794,309522645052762382226627499,272037974948632716422618028,421300394004156906624967220763485938771273181623755012782328552365,3451287890565657022286874752040778948808175306423206426072644924119982,301049538270257989645081519,259946060457416992473521072,6277856098234363448656848758435269788133723912621544872881,28272950371534257853542694060751355007029023891578948641967741556476517298,231612009416647048164513788745331617710359037293578339611795747486119471520691,2456294297933648278081895177140,8276074915343750101992632363326389,1897365583239532703736402041102144253154346234944199623266511737806524888168438710,165508440006055502898292060618570374071,421299791328806572453218648489477131663886084309203251338004044729,3451287890565460859865949040799936791252185151927918354855956390517691,28272950305709053756688538635986183722728712285396644988064557753747545021,28272950399507634460750658289883904799065651868518538214050942013590641599,28272950399513862547253427449637826737325997146201638742244506981081455555,3763488853160777663870545042372,28272950379764794286508835075491630989317006206052179177464126374283221963,37192960029470453767117,229802758157049533232827521572483574067203791983132410400707946394886765190110,2476177510334555939558418127839,33060384707480843721696,28272990844371180389714856282147958331207889913020190778852173354254638054,1043089252608904377911237449900725812762035319534668143599943359569903836732987554186128169974,270825949931773150164196344,28558900523671824005096063351299065,309522645665335493895429114,37488252056408374025212,421300394004156888721438348097039647217372071609663266321035336701,307103758792315214134680574,28272950374823258295629782407216887700257831731624302072928655476763040767]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5976937909019480667592233160132676677473948981081291456269155938071477180231054733676155022868721739925482014866013545859945902886819721730377827677346422636019965136692242051417021542061523300360902554707432686459668861671946415155180335100619110955526942427008336640728587119204568498039601317904578689199776861391027788140142651042355941258943089286145976005376014217984618931476940250278918744239682947805840211699772621605522032651539152498364138435888637338183979082396581308683979897099509974511241869024728483479370310659686131697143087958094982872980867076339073569238129811307641202606007072023335319446555811798796415398375936158936718424804746685047127203606817073861529872754430057705735430495965912540850838480965275513719599722960212087335474132771756204969877428224775432085028020885032331761662061428727210349444407116667531417066593546666624589206911290717445686795417926806299640304705093097498055716411965654720541653411167374057367565642056765467573344711323932923927540746826533382687164063093029508929127803161747599015524715648699651921335261506601774467380818158231733665837223841750452795736658880072586390237729482813882768012606113593708596581832987611092006538432272651559230277158175774981592648819939344952790272258163937387047412091742440007982624424544745744042587496432451357195387679708868224376383957638116999998092713388672556345458100733664504014089581367353299057398898076222152567466121140149375765613214795390537117938684322479648153730673099498876221065521714286596560919746379724026440619787060657178160992721015072491574107127350363916562930764443637874453110170619826207421119261476776475726800498726193476966921970358454931586795526049427934523434297466924390282870001009843079164329379699318001834285989348401104320092599696223879458578070030236781717367312031510700456749305712333639119801039961926702741791300462754339859325799082323033284018803506304623917596161163174420047596956168293755372004422176611080432297632858701106669230842375756450223090978544232944271875147062560833986604721991594051236112059327305693606706883431476198919303310050043525641213082134742447955777581020912326306357791320216474601549717194510429072223028529984434691900463007188402939153724993285379855921600388380794565168433708098678954449641626098749887757268896554614934622709438459813260303782620511667873438259702249139393440722673952160461749084811537074884183595307118624743092976844419149133201196932428804840652422236780795405735881294026937314595809100820006187193703111440037794646640226545402342574183188503844533992018550476046788056503183158184193085938078174248006041012794413661378525515784757678649213789100477977944738839499850893187015968130682619100863347228947393337244455195489865082760083557763180859528486466861333827975893192850525006850790275772035445936194771977200334418541214671863274733949653070566399968948636786535382594077381183465030976262718254078347238562440846301799703033399106915042515379671786781706958134257210131261523870827490875387727835151783758433857693712203714992163020793928831519690442299332920109755745740724657967763142762058854788498347173737801375341494908)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1897367392822359174072698766739873752064637792554889734098663010992082562468191292,290164629966060217620405321,110348280337824833009084591246181799307020939500628,2377054044537694143150382390380,2297839180797813478421978193025,6277856080696209985323127547523960974528058498339419626631,28272950399514263987525348350956051423046453223992906038195041220038663305,210377886208041803706735754,207960034568812545357257867,207957673385571110534651020,154206675261193696308501428277889604749,3451291182177275372537935950257647842476547417225383734492152730655886,309521760131525973862292626,3367348036162021218834153348243,290167877674017455007472793,252573441449161905890641610116424440986,252573928226992393530623672071119346845,1822459324789465032247671528629,1897365582355893455572169759310170978443678152488776684567942440039244268919758007,299849023030805142542392504,275659881097753320232754361,270825949643542774012484800,28272950399512255364021866965130814869499628159576547060314577060552940741,257528356446190116398079174,307093724232047619951336648,301049538378357579942173897,28272950305709053756688538635807777764463537220400797798341978488874900686,766339853600611570474014454550683910693270109996096723,1897365583239680947241569374043417246759144558717056254165348746271166829180132583,3783299521305122776650426031337,24795162366590891302123,309522645683363088960822509,307093724520278011135433967,2297888753102746234881818402034,213361702351337375279961363792849181941,304675872952972190298807544,3451287885542700468967963838671110761544427311862548278345789170687225,280497946928776286155480319,421299789931014981220491773539114757223543725950966529584966573313,31731822944967077960973,51428270752439731173106376349561488400379967941963254340689166,3451292827680655587492556267872079916678138610729520463639261091896595,85080734143383199721626390246577937685,3451287888958547329545282783469670096476173070898988215379759333285151,421300394004132956997636279257365334888884256751081489023816867246,421300394004132956998662129871380908510464207876028073374898888171,31140950614475461434860,8544987157372205416719524652051100481663418462671982239701245485998946703001952638959812713815551]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3001463282430433298449036522029249393415245123679824157158761117500498461950485420170987102956090888427037217365236312944380363929144447374814062409228195728378344368508571333225968181612122479318347854735330122650650996014621979522819429516143763738821203697872077646599050460234019838581199397816132623586043302949134787970631465303805548578978689038142704484724612721138379102570782472989061014060672060079164958128987782518373582981248006917246524423291651667925156663001657165873868271070474082369610821554714328204203982148828347114618385820906880548174770962195687983021423982881926572534888618687023828262103761852364659150653012323388285523648530236523398543303360274599631758199249953049864435145167793463486948361418586886271197772568340097724233016164202993551357895892336829958029244349651117025412446144617203417141012670746304608275493308520817426310589217695519671266050202997960979663248213252833601566208320654046567027325123726629681798972817800922491951029686749389569748578018996842228844982562962385023570181493250222530859336581649775768921144980072105230481880088057219617237324296854518669209253254053816772349715053701304802014753066266845891973352675126169815020396306186336082978777625279147956205549036423012393533676166939761517830468553840866455537246020281359149997154721773725975758734503002585978259303929924708148627153312492544195908776544229420529393211163155364168594181821049097538764482739965408596825114938155909367713366623586550933994388162983208050054808205864478242700682056249655370141003794827147905312803074041002257800328349782830483880106082984805081350574273848690467895926454036523099691176938937543255392915728955660175770423844719736773555842051023663607716269891226402951104160579632687391563111046699102941306557411958496594786289576603504024928521429400815262777068305718154813834379386214489350952308526755314041634994711394483669407439554111926555531999373410211721278642506923607365708983716355737182745051046523672007621073472959622800324242661358884567698924612895394131471655603177088308425422839338900070256363003964942428989655580565538908686345449592778599049219685744973084266357928364530533682242259649977205442024089384727429561662232727306528940328891573085046538306641648245975345173755422496125292555241480548831880178923399492103829762304901701881572206379816357718990984702549503470946340666421135517210640193745414520678154212169291115755370470709044543227334219281708166735381555736766754431493850750899221195963389060706901336496551191068419888856449972119550672244801212637796191918462174467943355090194970117532025860902382279662530092623029061280561134365870859780286397524902653076472396731122274667057150455465289131800945882373060277547318810255463121060497174613641486992941173300487197744989318812230703936480786208300409520894247196154577950387946293596783474107889841775643566163594769453171150848499554008871758686142158551858520347433424307487474224266930890009248191403950048378086957110849502588576177977577219407139044433020406274211323671697505552263451039290839597676361102570881996830011933232090546)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [34535710009978527063642,51428270752457636352250522370283854352913047255351009865539164,309522645521136743473454685,1043089252608882131354547035909349427976063623210610378147396057967000496699542996260207107681,252571494337839955330280902384207961698,170161873905282970235151148285258767980,1393966071032078092166210362582073963585135,309521759861241826231230066,19797890041791246993900453969010291,304672625263262473118490228,421300394003986278135552069149193539109198657215301876452619624056,279289906697023172663287418,37783526022810445782652,127330048883916951220298003668183235094790982663842417722402539904424895740262393286925959,231612009672820853598816486676638739893329621906802225915862947832729938337416,28272950399508237601961672106736618549358814928698893000559340203897953969,51428197183686361073003450454079355989345374649838588037865226,18824057038719933631408865756585739,137393286211471590292408597308477077123916475342627,3451287887953916701982223430303313176165991094145800829583250152136649,207957674394395020325429219,231612009511026607554228882499172030232241353099931881654285323305669492645887]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 128700884479677701709647659598658352902244838897284350356132011102357523567326581162659432866427452885530150856748749763398284510603747499879242599421938604001649715426437280961464272833615309154735293144874165861731787179005099447372654956140467344840265435896180505140780044563944446688057666951860492571389042150138501764733138216973807359925551986234880885925433294799476227290160570775761405527732039041766715870542383804958079339007514558210494036111426420845538131851275597983385960903733029708637050543375509455522278128384239271097444854265165557347977504348366652004389095363033922976478682457626029478742355069388490340661936315865094985462855869319628702715425483032389543933713869183644763907759145291011751228671785605536487308098184326220947547928411139920777272560479917695435383211253046733181664458782742641290866543780021635612740499483339794412629925428460052908895174211384671782347268718709376169314503856830076438798256286941371330292719273969440131485702654800387378628713763883204980259850862960775875528819703210075087987416381283938569873245963092871073410922179903658970860871027700374374772358593619169478408587376551428319891950605256832085451556461602515592642525375350350272606246827556922317955140968636247711461415939745694060776978806972044194465149013127564665456292325497943696031787051353173618067576338922215393600093220732070944708660085916264125615665469850726511462968583678346189856721546045624168829741222129458033591202636012628881736994822027486724418022077238971575847147388890110648343418265302933292598105428954618435155111183668065033196718142898527704160263773617175861619665433315699038994638746899158223250553508814847703161919557950809561384501730756781704930413894902484467703511261054169344087522792361798499340986539169419160119046299091604820580604281773577582829209910791438715380615647323091806500579102206371800688508193361198011992286002731957901965595497063893759001283544612307290718962254875278370716433462237078102718882656024056985335542248594601043170560918022576983800720346712408367291137714109179595123326007830295419334507501446223179067893099258708027715293193532630238468485035585387317736301655688350161615629120099237256491504639195072681415598041095643606053540508722798734523838846902954772276760468803335264641259259317497887520890206857647536067749790646533985331990143290845864859014951764793277710391941905072543074118144275882966845790195589081136324055237355837216390192742170182600323331717558386891656078402086098871599580789878614625954530786286953754414097933284752793770576224762796816853355826869263337821678460207588867440077540005106307291855298265837426454559854867253476162399787365425775610507434012130056444937588123363007209505344590664111025107757786232159260115943497850062103816364629748656608090246428613265368174385153063021342858261413659457920024989534861670860780759015864368225491443712727698772266651510533618031521880867253)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [226096285172231957805473936,85080734143383199721572292067951681682,28272950305709053756691532522090256081344336521131211912541744112402866335,766339853600611570474014454550683910693270109996097705,2525698735879272693659459166413,766339853600611570474014672428130824920198492241961229,3451287887953107535356449251956840616191110546285664868417841153351950,51428197013063352199767063528583576354026176224097223016620303,51428197013063352199767058211347143998644641879142141147390224,51428197123811196485606324088864160129092935873840883031777553,51428197159745504402157409325415735541807093406044640791929106,51428197159729060724650594207286995299326417950640190021083411,51428197013063352199767063529070482943576086009581467478171924,6277856096407486401993220110829249192949745366027241169173,51428197159745503331721639795945824748092616318923288504869142,51428197159745504669766351707783213240235712677824978863694103,6277856080696209985323127872161356876726181787885756129560,6277856097138237220658671569931091609307886875855207440665,6277856080696209985323127385234955450484551760726209765658,6277856080696209985323127385324105267200393359956567302427,6277856080696209985323127709902080047512818396307745841436,6277856080696209985323127385304298226571827275558181314845,51428197013063352199767058211347074646197148046710275778191647,51428197123811196485606324088539621768393880580973328625213728,3451287890565289103617698044940482686665179748948688521847045914272033,766339853600611570474014672428130824920198492241961250,766339853600611570474014672428130824920198492241961251,3451287888354842049415083103358762304032516525837837132100621715808549,421299791132638165217826750882982186833876888908018390914575540519,421299789931014981220491719083297682647359026853768059215537938729,3031295802897130322784969667077999587778607150459437439952469367965639653980709162,28272950305709053756688536808395442429361574514852571040292247226691789099,28272950371529838700355208469098175918595463243970994554499425617962770732,421299789931014981220491740867355235630392800884330145360598966573,6277856097138237220658671569871670487422188622660049477934,28272950371529838700355208469098175919924691239755910427403232678243115311,28272950368243047871644749602701613490034062139902392554973460002140758385,645089214666925831876947686612047651194736416606778989786119971187,671417287584065128551427193532965583832632765844053678069189091700,640152700994962213750482779064375924237960784397015660665565520246,231612008904368568374792433658478698710932547189292171688226655390157662757239,5500250419888661533093291569422066692289196104425193638629672393548152,671417287584065128551427193532967287842236725995299054898195112314,28272950305709053756688529498478481247565187336712720521403053380119470459,231612008904368568374792433659209003389454828534136499526023206820240482541949,127330048461455845465609391788980981750407891187066122243982162660688850276310420338680191,150207160614561895990186377586798141723966820176750482488859713168515592111906881721016704,2416734624242149630103517405570,287758586387105632583098755,10304583293725960485695732975640966,28272950305709053756688529498746128312207609879390308618646112909946429832,3451287890565362762187286248660208637941805893206402604240245823021453,301049538270257990450389390,3451287890565583441544805561246479514184134902332944323948441175499156,33059411797997385589150,421299791328806560395696325146642025998337386028448931890991112617,28272950371529838700355208469098214033543628378526685024879600076606841259,3783299521305050683868794790316,421299790960938788014758164289578131539819806070692609788105105837,421299790862847103701065352622631405433053120237030204256316989870,421299790862847103701065352622631405433036195275555599447871103407,421299790862847103701065352622631405502388642769388031313240302000,421299790862847103701065352622631405433057955940308662773015814577,3451287890364446433867415238843424082058386274359869146979680899735986,51428197013063352199767059539844002379198046985896752422232499,3451287890565460859865949040799936791252105895960110239381891828326836,3451287888756576557485944389689706713547421100979266916561307967594934,301058836402119036642304439,308303683645916501410685368,3486190280671449630952771199417,3486192698523052831414101713338,301058836456188620181381563,696982702843813119293798148640189428179388,421299791304139966033317219872259667780276180813198336643721765309,421299789931014981220491702749747803069296712786794709576418501058,213351479175094277214083173126054519238,421300394003986277770087435042978505453871914390920309010785542600,421299789931014981220491702749748289985780111604306318986675397066,421299791107980536802483446002391248305036605309999729004220686831,70000434424326140521321245497179390022926203325014282792205824115435517162455922648745604643650544127]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 315577802641499034050873603251614671314292526885988786123615972948593006084508427579645666962762716449281835800248680131262773609909635037819531718672298760073296886958896235149417095843193834408874115094242708315421704628516089184503811210662560853113365110625207251973629548454609653027361377598708337737017007346120002386257386279216732441839807275317435522260340930930749331867893407039260553494916429715358454587727274497042447250128560815530587670891326909831362629519076835520611820677444137729434940095486441442941216086908969252540135691257215008475597693831710359415511247603080561129654141157951483182074912020387082762393644135444675811280407958735957281793787167001732738609955995662094758200553222898000545115001583262504522504949264215009795270850701568210349669986295940967552961113936626820216216316551304710873485813292706330034000153354334933914987332484242789561202479713685260477029126797924064029821515869162827083765087621700968408936934039067456999841594043327997301051097283183080903281850004292631006865494149408467154643247296821557722358750835421759830726169436042204438317382788596497600757049575995656783372136304431655337698735912985816972304211396077522067314377751396517362391393197958296688079420708715071279030990586676944325181231956514625678896404487208176009519935869725990949392854715734978299095346592776399918984149459631612710503087483562042861457121046283688333709714612073482559087182477894702550694689266475778599203494751455610908334042895307605834631858423352118756451732272789566019102119434863713974270775165355296772081320947258967356515563394366483602461304289272826094970449842469966584351571976793920002744303324272925494532198468268393605845015611814415419013461270741852610130584107514889516431695927340634181739540980093805560910343100406200589685248756144868686108239160354791402834822721888228904106446354946616753949258405495552233385093267459703835233085945496537474038830855705632813168225437444751575548410997965856152032277608886324231985844312688215151128383048116768733409620905767772077007604714608223674174175828153413133904489488907749494235298534405929040533717560957260436083078986252183061784104478790281865397810278808542664020329552706413424633655147515280333999290261654111181590393387180392479556162266808477032176992127302407091013230170787086929876555441816354914819892648852796854022537401178575375332203953655981221495484595986870565319923335990462558944480296142346930426995990830902454211499869129125556008665493036113085758085847378622105749444823115009111389937873481155529513741233109281332395368137668308407139576158271229017866052312362109930782036883628320801878891532940129088999797787985875190176668193595091686157978137289138227486540700398422217437683716353170150258574831762219937866397690974305644756563044454205735246218572233589850478840930899118583747883768452359466952605609482010455372421906175904929508157243703379856956755142324504227445373879977671525908854377392485067327002389221879052713181017588419721708570081221095256132042564479103039186445508713237295127456896653433792321948726023397062495121665229530539709044967340705227306782207817374328094880747644423684282702096044278958472410301988)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [51428197013063352199767053558318823616848064098086842646045211,309521760131561157966471709,3783299521305122719464814518815,28272977364394833437655289941343314826112886772596622207688632222205518371,51428197126812390588508954177567310233514891098267803504779814,51428197183694399688837028479784274844040805294031612060541482,6277856100792348142243988520248795326903965052110625481260,51428246232511077318884642613980327652559770733802802226569773,309521760077504773130822193,51428197138786473681567003374655085200245144059495750877225522,51428197159745503911541014957742026428021291407780687660360246,213351479175094277213506707967919956535,421299791328806575377203172274901480228675182515943649895693328953,28272950399513862547274391594632925903731288951980807692283602176559718971,3644650234838872560057064104510,421299791328773644822266230879951453555741347790399465700623032896,3451287890565313734301869202412832425302520425711101990521899303477825,297428516934256602317955651,231612009564892198635487746854854137254383059431765164787948140194962311389764,195469645997837738547566514661713618310630015507559348531553945102022426972399872766812742,696981374102783342633197795423546388783688,1897365583239748412936253954962137192040417568748097912713533858466152390228615756,421299791328773644821329583246730002397013351818235504310461833805,307104349664727064778842704,231612230569135640964512619396981805850271485139159792930473480089858548343377,3451287887953107541343490887726961621636623058449181107078799744213586,304684727138066730312475220,421299791328782623191263116316082257312611326987034398095089508950,304675872178458608581354078,421299790715754474195248808082801446225411276068970466790096151135,299840168900026480161596000,421299791132623193960429342446213837837371751483835790455588430433,3451287890363514601744934665231668805888583713172876467261134200545891,3451287888958253057475266145380953449636124808229964701555397434974827,309522645683349901532930668,421299791328722752045805221850365817059039269148013644414461059708,297423793991242603572077181,28272950399513862350995222995931233811443026672044459475738491261855638142,421299791328773647745447911503345534948243298969146691904535962239,28272950341912363680186525955262233169000000735731202150531417214842479232,421299790445942463148419459191585332645448231925619172311225508482,2693845784153945568554172949124,23204334446100956482164211436692181,1897365583239465267668433036180592284422863924343612708656580380595024926845346524,28272950318873692866076615120139211084732892391495218339948523997491012509,15543218806330059260938646458615869438323572213174375955242293358043918927498618774432,6277856098234363448656848758435249236394790463925574869922,3451291182176098266286514112870210311005721410993469880316722412266478,2416734624242149627904492610544,421299791328659894687171441614633202256583544608561911301338473457,421299790936451784069789733136786926511529346051866277883618960370,1350381342929577791822568420528339760882676,217629966953473944232961014,8544974929684698946868595448609917193758919807536511210863019834531291387814637844378976137421823]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 433792666757412492227364504474069829078915385465969498853347569212111836405036159331619780172281818515395179149950422652875854115152735136687755647509790709822120961586307230738973953492278690085555516531104816607962228900196109111399796608006471151291966322121558979223268143961052973581473074146313689010102404787740291622269641312267602667845287891430984832961206237855395408181261227165417090614368554047772761385748722986920512229740979822417743986915201185154977410992227971192032233608534143019852000460046963461800140108882857627136545999434706459156188244662760854589522508731970370618141314358178746702057063946733828824411145043787648757822215304883926243582682279516271403456371913049213080907078673715556806484835796074952909437628855471961126279134016479002892020994543641655033176349742490309216251262012482791682792079022259800369144132010376350576319972629682555450830992203175623236337113597038285963845644816191749716225350699359072802524082785606035770050246324789955016593592352470616162258029978134958389893863192351519843473233984282259025377380384201052615808782819746945568426943916620689609796637232153460658088333905986508859947888483497577569502658873080071189932692226290048791075796454415757251969826122391482595750047379960747797129913588143335973643004386427211101010064671883416431305851849739656898942843086240284657242067151180609078527602902003343718605412623341437955148820883840521984237032737740362999542395522003337952811471435237328032243399875542092160951580898431723455180071836527258903155980724118077935943828721217613522730290075031927593360943781542670810133775605055077933684396728167420678368995930665534716035162054799662201637995817065367618636892548393011360689387402784016550680377019621868035154003058709272877507036474682213100807752505944787019902539991616875514627864342234856390759299787735615229502151949717784006027464737394770268059899956870952256196993530516216276215575775623296553291820938946395147352394239519798703593296177986593445103059616903773601367692665304701682163688918836805586903356522126241958222295477927078479089237137436671949951464032672801642518983364357251362223805689101004529425901303265562949595326222248230183573432953712164334020155831311153745684834106822484559219117611409514920273621885934180378603550190989224859222714647600562792370503217709877026187652379086604518932354389301589047915523333442748136022625944961149689049116010822459942198701221509263701991274574705266703372332160641528260626440979208658843283831512309083525431062789498038504889727654601042405241769310010310008015884781424778789996681969408932628588885496584121096376766618932810918117186200223017001074301581931916089331505165898133616981996004007967449071879752657160570731327600581793071023809499473295849167294890060653226210473413821438348958283431223616563253202697816473403904597817215044684909469004349739649545454836179327073491846935132908916282924374071606342637222814673465884743331225125615172405794604072047549140152142979172910250720946333602764914504904017774038650784341257479598919257)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [20771653708118112554215853598090297,3763492480381408793662777599035,691536856232048327217488581724272520569918,2416744297419774144188091245631,28272950305709053756691532522045654588953433201946230929835243092950557761,23319278725499609588804,421299789931014981220491702749748371164936127782403225771645510725,3451287879114874726158634341070026195021734266433248518278218970473542,3451287889561124585197235471839899660020095159234174824954861523477577,3451287890565706098049988151354559682520955483462322152638603095614577,3451287890564381857277308494352134361877528836442330557630735560123608,51428197013063352199767050899862623992091245620448031690106255,3451287888355822900439129846247279183064407308567336133102026164708752,28272950381411705257945660469964315446835467122620692915315275254536775057,3451287888355920980153745263134214117274144928355087732405845915248018,3451287887954088389374382277361788659979116657936785384656327955883411,51428197147769958335596511239223642715824954850075175019259284,51428197013063352199767063528583576314131624176814460251317653,421299791328782628671894256306968200447630492851353129531640554902,421299791328782615152870295633229690048158108848760514562013177239,421300394004126972879182227875366749871572946251345337526753600920,421300394004126971417680590544463831667888113535062317870821057945,51428197183686361073003450454079197479827610058119717262894490,421299791059051427339060841805454688683554080741365407658307134875,421299791083460608148629224274640114376698574025923432537211708828,25680462072496139052445,51428270752439731173106377014337557350797336136027523311904158,25680894418060366620063,421300394004156888721438348097038673631947342650570746571707557280,1742414550712246196083825973650058978010529,37488323869906533655970,51428270752453250197067050087098143991709982913383287552386467,51428270752439731173106376349074522349813620410943051955873188,28272990844366157531226298268433310337503247601089844460318133263998559653,51428197147765939206093851256198582582534985071771121204766118,231612009025693265292474950961513835513991774619080832223861369183033608807847,3451287885744205317476048808909453571594908165727064644303194732537256,421299791328782623191263116316082257183812370165291805821893518761,421299790936406886739490927799139709313468301837502447635898738090,231612230569120831021222731155888181852207288792914558375108282915404714517931,231612009672773123520674151618471282605892038784872616234601145649005186688428,28272950371529838700355208469098175913278307673805786405130983263200781741,3451287879114874726158268653417589594305995069592894983267603501196718,28272950360011306799106765808013501547395689173715101272456613582720640432,1897365576944587312126501145982520494225550139107514884436449396005663406266688953,3451287890565362774159176910856299892407389235604977790173809178748358,36750094003724708783559,26043881732821378235887833511896525,499305107032317927720134097,6277856080696209985323126330549564181792587045299228157394,81853547903477443977509067310401100442682784654813,3169355006441117672389802468830,51428246232511077318884642613980327720260059444162792703043039,51428246232511077318884642613980327709379727067631130130687469,1897365583129104739150689242532219629875324166219111728907310751864756833686037999,3451287886547036746629832805497225142285751556027073234663535541134834,28272950394568509514465119304221247010833431944069411141307492391761913331,51428246232511077318884642613980327652559770733785209235219957,824323406323659698829022910954891579229426476269013355966496254614365902247391755303945446767563734164991]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 12092066067348358392882342440644297153826703287224002699500398591037185582635122529215080379149452501842404796594470469150094710613681303776981707710437456832929272200275171813826497543144337126847457720625487370961693445243429849242611692708708357601314239312631719786523453016615265423967761797644240595104465362452792716026284657327992602601934852844566931048319375620750947104821164298546692883040567472675305959113304221733942556413367766180217704980120267098450273588966281637023829496392147903423343249843718601620555490694543451190849734018062175244667501844438112667819223555188376673788816228492444517698468617956467461447551697618673087713545848031606600998434225475913512975437631771301652179168919291233842088056332258869172780035718624306733941491507735057172360092952563776182960576532348860316335619690078004929250251248105772738302688398079305783427907222557829208147942120572970451014447145604599579175971630494354062154964172164781474673816588711274595616706419668000996763722082569575649105971743051129955312299341137586016214476866532990663058500752154570942841488386264972137722163257044327411987628282486511074118515480106790378632310997677503352471513205696467038918012758233747152527519142931609820289135095241424686138966973098435169029282566005482710348596884141416037260575709896432872791480320646373296785353221721156265299172569624978496145896475441723425232720982204864908260338788373831430570472114008623413191625964356214984383247074386249723484670030650854371072662292556118860486639221013620125629048541063980434845750409690840701075538951059429572909215484751713534003691131333361469743243300756004430209715936902378131622240032602452942687761215682743028323431015422963329544226458520417730408557908863383797466970261811515774492943454199243626901048970232797870419253005490593626398656899320333538880153612561729083900930245524014183862588734148098703992113339858621819482430799001250108906608639134689586643454744163358247112875131392308558576342990404127058931425583887813662517460921050372268447452466450376916954810405275182898886872622094329743044242522605012478258600447609497099810258552348962554476420777221102328325961673269438944718869376774090669426972712581735449830754121995371812478851949053677649112489572050481496865293603069939300985292329904506122112458469754332724760162225176692456908963538204616351015063721346157322245486311319491743725448811705418798901459933713414869650908770975648749015057352473108415877673587067848368602633270003527271533842963046119932035232399930802191036471583318091341997495191115464003274540656681724200790119070390076869173108999386901448826061600357606287915187269753398482763045793409758446410841184928962093936183814376107522880053681592216065143695661910720238135286416423836366814129328839181328521609426735941097179215521748990720596628572078751917113708994286528058697046388613785607540344943640079074952002892067114789907329196930261496907810063905043307467794379777561091885000896939698168850840846272673266633918082272417602790363248641146834101318762794218317768153021888920607572718815385)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [127330048461455845465609391789583902288051230273782507980575673018555958512662461593593353,6277862088929574868027910475339395465400362638401514415670,6277865082087470423004602612510884077032911132157671286327,766340952402945327358042841367902725028097954470078192,766339853600611570474014424803855193255704637175932659,139589106786703696847567753974635011723571139421940,421299789931014981220491773537120916101436587270415196653163030343,6277856101157366723318654594842562081871022677108559095741,3451287879114874726158268608816099862021035715935509706592382381631423,3451287884136629680241347347506565698066241842217291352174877123454957,15543218857898472805331622819475923326028519852001488332532185799392984142218271827967]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 620259394390254344247237837025639777924171226456183642890911058033425315900712753582532671944128313290949095401355834313992244468700325193811148900824497154658078250276163100314664882213418997837328900291824285935404435174173534792657261460986815933364762773967467385974828879450569649774008322340894445995266527288230835625883096139018178278802656132325968454906502008620618634589639246814691984947277354396923357367641843850125179919896243782545147113505852195815600086462409069772433078240100626701087491095097514575710609143644645379459533075429715242586434496822593629311246569119831612343016125287081959768203906526641168762929966597609340572274288511426603834584575028510488807725063649996278107076323768562783909206642359376070133473864606914370251149892975671182824645970126981408465542990946799865147214288692759304998411477276420582270662395334282709828649637342198390182890526217440833044419196455472923131779703829478868671168402086275757101274509732634690015592786483640662280452108467180400342087262702779480251681820057920840161988450530062912846333198757006687736969497941535775058296427327713406031630210969257472269148723994492343868543853082201940742937316356374093845878044824699369769633218222068180286114288047048753296084500302055107871374009281591759334091005580649322379365514946715884684795573377849672058200245344515553765649419117891562518230839871501371836883335712448410546809805631098797961415918328262357357923974754054575560210793597126210418487487303685065345469889578479777908907881380008221082547453664546200776077224512582894682115582671318196653827752189100714730111634652511869512426765369758191289371717454223579735382385888265597190690336717887304836560742254243515385395083608407176714304577252866547526356775790354796317839657470398644843921578044629590560656387860640314694563608908150472383950963109060199201833066811451436895746971949239644496984742306967197709308546133614588888796629944205479482709568010621306095075035014990327512388606409619574689124151842247070990103051033840641685049659988238628918554234004604865833051354466369244821433038068222191588946847521109596469409051547479175530360167956350658968387388484995356626968780287776177111783928837421805241015626742795816958392882128646569557315575479743333698423680414728835841928899538366482802185192781683881788973763099242255229744595935356795185047153759052386634501515532452867050319210532596157439953569157616253840838940513716892338191695201161569786191260339809591543900410737965943638037436728900414843227537710360958668036270679398266146347170331888109178132728253487624126423604690823145318742608354594937654968464338908445511189846982619765271128981328686584171196061105359768519250323448662530980283572413249224054244379147065846645041982561805522402083829386748071676007820240227637)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51428197183674303550680107617432009397054878127931892440148290,766339853600611570474014424730110275447273699849185642,3451287879114874726158268831752743868259246978066427352408493602548076,51428197013063352199767057546002008701824237738272555742964077,6277856080696209985323127628623873112156236077351574612334,421299789931014981220491773537121565168304031025322089358946118003,421299789931014981220491800763034313351290670289338949985987635579,421299791328770650204474692226650603175540507017466621781714315644,421299789931014981220491800759710269370412511498445215104664250749,6277856080696209985323126167705979654036524163969636542853,35450820524995450486991064376415967256280657117269941462118348480475736458,526612886539798996841789905467920523998592197458785442932215163276,6277856080696209985323126168022949124049915360266855295377,51428197013063352199767058210616868260996988567372165291092436,3228127601539024905117029645573114945223321577568343260372901785971470319970196312709720027642712273687940741147361290730,4287456719496654607445181757550626682845489483875195783470191064376866639341305867974188726273765300234748469257962433023]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 591594467209374459407811378722442185625190184578245192504300767890644573400122541614233375851461064204171362934324974077036046108156748279432370147194087520190660900890799185904695125753360387720390509902131754295143757162262524437909863342545606691016528705644122416271018225581150081302591568390550728497422776468864452965291154364130379911516384670565171332068442058700105636191086826579740492062049161895949309946604274014072322297281171058647586357811711604613228079722523045851699962088918334378220761269694209625658278598149115616828153609489060456378084239107112740477566162694778095116478476093631605465620673301760212466134718729524497218275633826564823229115156359003696962633506365865122083457585580337781995425766588859588004222432281401063221861687253699055022044439279182993676037633024857682576586372053301784026824360819299973889429279195865978209099687892505811856598244031148526137841930860356264819922348355729779720202310169069490825216278814070160393279941952746566967047454972019755377584059112507079671463914001136276618531339530097325799901639541698298984163428162889418490836629148990944502097586166128332259062268723095127325791008848914094741415251907456272206611104896379622536272320863609950524381177558577988690683170485615719156937801730178550409909682874259461744551879364655199306832568961498951586813346415564819905083024144658957849617532750801323735670724214525369524276927632263036609528058691477669775294436396920708375777444472546529129915602353157060184779807490448846618423844669005758916925533394901446485033876792739851058392489688785694668548256286547641515709214605459068074178586963598956786315256318041872697392678877917685998683985723486315730067140899819323797316308021047840603409551519352499389649924580868429289973850774906947723969297546289263408753220800734365659784546262608435024102599485793623704397586724730199084154069000850930482864824352884645566710875653370251300950189770175296214550760875912361324655719102409192076786907724956229017915817312900326261876426094205506209199302281662516868142032684416059857739975387306825133679358234028444427024699251986597335334601607620142525056105937983847665649191466910285714425503601819640612371870354267587132165119064478682615985079433157977880758343444688005873657160023386582342302366612396690362395206656856765184006825614019776644873426113133029860238513767963724885948056461153042884118697637714139388822622973750828039979805067040628386908356636788202512858456953780910576379534086172586562178629643322575245241601655782242165511370603652174686494821860138703742343483150570319272616851818570697295164066150236398039064874054313834306936231650594197917769114980617200226189496825156432260465821189475338895715793814251662853920182401768967500389732915474824679481820605465309875087633599471835561860272772363758236891489328677390906556958682776509158524951722219033147774444786299203511424604)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93547345410230904598878713956312289483307361413760]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 129 s13 10752 (Replay.Compact.unpack 129 10752 633346354796397531327086982100316639304945040614172024857919471984610734093832299733182253062855980757761071500061740887288482017596708207858371201450162471107144429227843379701225815464348982902313318331209895571225790909638228142462621363643501457707213613821099905539772864262838235364634808957777546716708263535415010930923071597557271841814410819732676644759673601420093823564810685081467719264849317032784837275384529462444280024095034571663095119919919129982245510593741978021670534582461574411451066575264621633216913091687974356138993458903329581726801741225992008083036365739733660408913609978358775196554290139641257957156733472498116769503278921204634877607121578589296725065901032344)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 123029094814648457644814330417690022690484538436431896361097398399721850011648 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))) 10880
  rw [show get s14 10880 = 123029094814648457644814330417690022690484538436431896361097398399721850011648 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have bit2 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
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
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (123029094814648457644814330417690022690484538436431896361097398399721850011648 : Nat).testBit i → i=29 ∨ i=44 ∨ i=57 ∨ i=62 ∨ i=65 ∨ i=156 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=252 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (123029094814648457644814330417690022690484538436431896361097398399721850011648 : Nat) < 2^k := lt_of_lt_of_le (show (123029094814648457644814330417690022690484538436431896361097398399721850011648 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (123029094814648457644814330417690022690484538436431896361097398399721850011648 : Nat).testBit i.val → i.val=29 ∨ i.val=44 ∨ i.val=57 ∨ i.val=62 ∨ i.val=65 ∨ i.val=156 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=252 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
