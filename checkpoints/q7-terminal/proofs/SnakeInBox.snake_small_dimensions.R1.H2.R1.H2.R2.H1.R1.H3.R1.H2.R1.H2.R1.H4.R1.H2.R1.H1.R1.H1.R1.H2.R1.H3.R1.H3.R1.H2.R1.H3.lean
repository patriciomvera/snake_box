import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738238467) (leaf 1275109379)) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 20342374440963) (leaf 90719709601923)))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (leaf 39033669476355))) (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 22541666230281))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 92919001325701)) (.fork (leaf 92919001391241) (leaf 110512261243017)))) (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))))) (.fork (.fork (.fork (.fork (leaf 111611906973827) (leaf 24740152582149)) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 81000834017453136196747268)) (.fork (leaf 7527046286980976582794) (leaf 1171471)))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))) (.fork (.fork (leaf 7600842263877932630150) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))))) (.fork (.fork (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (leaf 117108257235091))) (.fork (.fork (leaf 117108257235077) (leaf 6641530511650192507012)) (.fork (leaf 7822230220957683957892) (leaf 1237015))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 30238247673875) (leaf 47830433718291)) (.fork (leaf 30238650343447) (leaf 30238650327059))) (.fork (.fork (leaf 47832447049751) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (leaf 118207768879251)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 7896026202252887867526)) (.fork (leaf 7896026205551422750854) (leaf 1253401))) (.fork (.fork (leaf 48929945346057) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (leaf 50029859676187)))) (.fork (.fork (.fork (leaf 50029725442067) (leaf 32437673615379)) (.fork (leaf 50031738740763) (leaf 85232590957989897410068490))) (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 8043492070650799079562) (leaf 8043618171440365453450))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51129237069837) (.fork (leaf 51129505521677) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)))) (.fork (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 34636831121435) (leaf 34636696870935))) (.fork (.fork (leaf 52231030431767) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 18144022470681)))) (.fork (.fork (.fork (leaf 18144022470673) (leaf 53328528793629)) (.fork (leaf 53328528793617) (leaf 18143888220177))) (.fork (.fork (leaf 53328528777241) (leaf 53328528777233)) (.fork (leaf 106113677910169) (leaf 123705863954585))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (leaf 106113677861009))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 94019318472835))) (.fork (.fork (leaf 98417767637123) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083))))) (.fork (.fork (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 125905424130211) (leaf 125905692598437)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 1368103)) (.fork (leaf 30239724216359) (leaf 30239724199971))) (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 127004935774371) (leaf 1384489))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318121824393) (.fork (leaf 97318121808009) (leaf 128104984289417))) (.fork (.fork (leaf 8560118005452542083208) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 102816082665643)) (.fork (leaf 129205167022243) (leaf 6862972516324592599178))))) (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59926403964941) (leaf 59926403915789))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (.fork (leaf 1433647) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403519221903) (leaf 1450033))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 62125695688721) (leaf 62125695672337))) (.fork (.fork (leaf 106114751783081) (leaf 132503030849705)) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751733905)) (.fork (leaf 132504104607913) (leaf 132503030800529))) (.fork (.fork (leaf 132504104607889) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323))))) (.fork (.fork (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 63225878470707) (leaf 63225610002467))) (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (.fork (leaf 1515577) (leaf 31339772813353)) (.fork (leaf 31339772813337) (leaf 66524279136309)))) (.fork (.fork (.fork (leaf 66524279136297) (leaf 66524279136281)) (.fork (leaf 31339638497305) (leaf 66524279119897))) (.fork (.fork (leaf 106115288604825) (leaf 136902151184553)) (.fork (leaf 1531963) (leaf 94902964506261946789871642))))) (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 33538661785629))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373))) (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 34638576148511) (leaf 69823216705591)))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 34638307647519))) (.fork (.fork (leaf 69823216672815) (leaf 69823216672799)) (.fork (leaf 69823216607263) (leaf 96111964126363120197550110))))) (.fork (.fork (.fork (.fork (leaf 106115691405487) (leaf 106115691405471)) (.fork (leaf 140200686117051) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (.fork (leaf 140200551768223) (leaf 1581121)) (.fork (leaf 9445602264933595545760) (leaf 1613893))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125908377215173) (leaf 125908377247941))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 5839069255) (leaf 4899528711)) (.fork (leaf 6912925767) (leaf 5839052807)))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (leaf 15503843527))))) (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 40136939708425) (leaf 44535120453641)) (.fork (leaf 57730333745223) (leaf 48933166964745)))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 8560262142083443753096) (leaf 74))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772377291)))) (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 51132727140427) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 121510062301387))))) (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 130306960629963))) (.fork (.fork (leaf 130305886871693) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 62128917192777))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 101553901283135817486237712))) (.fork (.fork (leaf 123709085556937) (leaf 123709085556881)) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (.fork (leaf 8855378520966094717072) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 102157552558725185994768402)) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 1744981)) (.fork (leaf 51133264076821) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 121510330785989) (leaf 9003002018649834406084)))) (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (leaf 48934106488855))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976533143) (leaf 135804116066455)))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 66526426865737) (leaf 66526426865689))))) (.fork (.fork (.fork (.fork (leaf 66526963769417) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150562459341049888920) (.fork (leaf 9150593986187843141784) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909905995) (leaf 104576584825608357357961242)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 122610245001371) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 68725987057755)) (.fork (leaf 68725718605909) (leaf 51133398294557))))) (.fork (.fork (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 68725987057741))) (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))) (.fork (.fork (leaf 123709890928845) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (leaf 1826911))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69825498701915) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664121374) (leaf 123710025195735)))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))))) (.fork (.fork (.fork (.fork (leaf 8265145767599913156766) (leaf 1843297)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))) (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 59930430971941) (leaf 107598678076773038304280612))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425541)) (.fork (leaf 130307497681093) (leaf 125909316706469)))) (.fork (.fork (.fork (leaf 130307766132933) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 1892455))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 56631493189671))) (.fork (.fork (leaf 61029808136231) (leaf 65427854647335)) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)))) (.fork (.fork (.fork (leaf 131407277777095) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66527500754985))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744)))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 128108608659625)) (.fork (leaf 136904835915945) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 136904835670185) (leaf 59930564976683))))) (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 138004750229707) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 68726792429645))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 132507057873125) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 9298240007368016167084)))) (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292)) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 62129856929839) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))))) (.fork (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 140203907735787) (leaf 140203907735783))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856913489) (leaf 70926084186217)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330451))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691))))) (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 136905641320661) (leaf 134706483732693))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (.fork (leaf 66528440377399) (leaf 69826975260759)) (.fork (leaf 69826975260727) (leaf 65428660215863)))) (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 2039929) (leaf 70926621024345))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))))) (.fork (.fork (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 115457101795695841518534718) (leaf 140203773386943)) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))) (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023743073) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (leaf 3162371)))) (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))))) (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3178761) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3375377) (leaf 3408145))) (.fork (.fork (leaf 3440913) (leaf 3457297)) (.fork (leaf 3490065) (leaf 3358995))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490067) (leaf 3326229)) (.fork (leaf 3326231) (leaf 3408153))) (.fork (.fork (leaf 3490073) (leaf 3195163)) (.fork (leaf 3391773) (leaf 3440925)))) (.fork (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3408159))) (.fork (.fork (leaf 3473695) (leaf 3490079)) (.fork (leaf 3359011) (leaf 3178789))))) (.fork (.fork (.fork (.fork (leaf 3211559) (leaf 3326247)) (.fork (leaf 3244331) (leaf 3326251))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (.fork (leaf 3506477) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3375413) (leaf 3391797))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359031)) (.fork (leaf 3408183) (leaf 3424567)))) (.fork (.fork (.fork (leaf 3473719) (leaf 3506487)) (.fork (leaf 3522871) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3440955)) (.fork (leaf 3473723) (leaf 3506491))))) (.fork (.fork (.fork (.fork (leaf 3522875) (leaf 3244351)) (.fork (leaf 3350935) (leaf 3547567))) (.fork (.fork (leaf 3178821) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975)))) (.fork (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3342667) (leaf 3211601))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277139) (.fork (leaf 3342675) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3408215)))) (.fork (.fork (.fork (leaf 3178841) (leaf 3359067)) (.fork (leaf 3178845) (leaf 3211615))) (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3408225) (leaf 3440993))))) (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3457381) (leaf 3539303))) (.fork (.fork (leaf 3178857) (leaf 3211625)) (.fork (leaf 3309929) (leaf 3457387)))) (.fork (.fork (.fork (leaf 3285391) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3359091) (leaf 3424627))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553)))) (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))))) (.fork (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10469212167) (leaf 10470088732)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (.fork (leaf 12214255623) (leaf 12214919222)) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 1695751) (leaf 1105999)) (.fork (leaf 14227767303) (leaf 15033171975))))) (.fork (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502)))) (.fork (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10470121500))) (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (leaf 11677319179))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11678081070) (.fork (leaf 12214255627) (leaf 12214951990))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 647179) (leaf 1695755)))) (.fork (.fork (.fork (leaf 14227767307) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 85771570872336))) (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 102264245534736) (leaf 9664323600)) (.fork (leaf 13892714512) (leaf 123154966773776))) (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 85772107743256))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86871619387416) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336))) (.fork (.fork (leaf 102264782405656) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (.fork (leaf 139648178307096) (leaf 86871887822876)) (.fork (leaf 94568469331996) (leaf 95667980976156))))) (.fork (.fork (.fork (.fork (leaf 100066027552796) (leaf 102265050841116)) (.fork (leaf 10469629980) (leaf 13892812828))) (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (leaf 131951865233436)))) (.fork (.fork (.fork (leaf 138548935098396) (leaf 139648446742556)) (.fork (leaf 94568603549726) (leaf 95668115193886))) (.fork (.fork (leaf 100066161770526) (leaf 102265185058846)) (.fork (leaf 10603847710) (leaf 13892829214))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123155906297886) (.fork (leaf 131951999451166) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956)))) (.fork (.fork (.fork (leaf 11543371820) (leaf 116559775957036)) (.fork (leaf 123156845821996) (leaf 125355869110316))) (.fork (.fork (leaf 131952938975276) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 100067235512366))))) (.fork (.fork (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 138550143057966)))) (.fork (.fork (.fork (leaf 139649654702126) (leaf 102266795671606)) (.fork (leaf 12214460470) (leaf 13893025846))) (.fork (.fork (leaf 116560447045686) (leaf 123157516910646)) (.fork (leaf 125356540198966) (leaf 131953610063926))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550679928886) (leaf 139650191573046)) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (.fork (leaf 123157785346106) (leaf 131953878499386)) (.fork (leaf 138550948364346) (leaf 139650460008506)))) (.fork (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16912449615) (leaf 16913129596))))) (.fork (.fork (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 4] (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 0 [4, 8] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 8, 42] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 8, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)),⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 10] (by decide))⟩,⟨(m.upC 14 0 [15, 12, 30] (by decide)),(m.upC 14 0 [12, 10, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [23, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [19, 31, 7] (by decide))⟩,⟨(m.upC 23 1 [19, 31, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 0 [26, 25, 11] (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),(m.upC 27 0 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)),(m.upC 27 1 [31, 19, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 0 [28, 26, 14] (by decide)),(m.upC 30 0 [28, 26, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 40, 36] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 49 (by decide)),⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 0 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [53, 51, 63] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [63, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 0 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 9 5 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 11 1 (by decide))⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 12 1 (by decide))⟩,⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩,⟨⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 16 0 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 26 0 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩,⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 28 5 (by decide)),(m.bitC 30 2 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 0 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 40 3 (by decide)),⟨(m.bitC 40 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 50 5 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 1 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 3 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 56 0 (by decide)),(m.bitC 56 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 13 0 (by decide)),(m.pairC 2 1 13 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 1 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 13 0 14 0 (by decide))⟩,⟨(m.pairC 13 0 21 0 (by decide)),(m.pairC 13 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 13 0 26 0 (by decide)),(m.pairC 13 0 28 0 (by decide))⟩,⟨(m.pairC 13 0 38 0 (by decide)),(m.pairC 13 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 61 0 (by decide)),(m.pairC 13 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩,⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 41 0 (by decide)),(m.pairC 26 0 47 0 (by decide))⟩,⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100441602,5100507139,9395474436,5100638213,9395867654,36243148807,37316890632,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,46181904453648,151735020720145,81369497767954,362878838411283,433247582588948,50583172648983,59379265671192,59379802542105,332092513292314,340888606314523,464033908625436,340889143185437,393666775060510,464035519238175,85771840229408,94567933251617,94568470122530,376077273894947,393671070552100,23356280869,19596021798,27651706919,23354118184,27649085481,55572729899,57720213548,62015180845,53959954478,57720410159,62015377456,62015639601,57718050866,62013018163,160547220000821,178140479787062,230921334984759,195732665831480,230917037920313,459649822396474,477244156055611,512428528144444,459649820430397,398961164933269543421546560,55572860993,58794086466,63089053763,55033827396,58794152005,63089512518,63086891079,34536232497912903700553,204530908565578,239718501879883,459650896138316,486040249208909,521224621297742,486039175204943,521223547293776,521227842523217,521223545458770,21745864788,25503961174,29798928472,21206896730,56109797468,59867893854,64162861152,55570829410,408630210234900743977504867,208931102888036,195736424386661,208930563919974,477245766996071,490440443531368,543217001664617,477245765029994,490439904563307,543216462696556,208932176760941,204533591281774,208931639627887,490441517404272,486042933760113,490440978436210,230925093933171,244119770468468,230925091967093,226525971714166,244119231500407,261711417544824,512434434576505,525629111111802,525628574109819,543222907768956,239722258862205,244120305373310,525630184984703,521231599505536,552019000922241,33021464706,31947067523,31946543236,31945494661,33020809350,33020285063,33019236488,26577834121,26576785546,22281818251,3664450022650534889795930886284,66311590029,67385331854,65774129295,65773605008,65772556433,67385397394,66311000211,66310475924,66309427349,67384742038,67384217751,67383169176,60941766809,56645750938,302267762492004626020765851,547622564303004,538822176313501,279308438048926,266113761120415,266113760596128,266113759547553,279307900129442,279307899080867,261711418069156,261707123101861,560817778692262,547623101763751,547623101239464,560817241297065,560817240772778,279309511921835,274910928015532,274910927491245,274910926442670,279308974526639,279308974002352,279308972953777,270508584964274,270504289996979,560818315169972,560818314645685,560818313597110,552017925607607,552013630640312,379611858025047785011482810,30506011840789780536677429768097979,33945864616760112255166,374793864665728548109258946,2525699939344351588941450088644,27451673835331179581639,3367337155829698736959615799496,1851340786573205404646491160354512563736777,311907879299243541086212299,23909610725211147210956,2416152782,4026765520,6174249169,10469216466,36780085460,38390698198,40538181848,3490025690,4026896604,7248122078,11543089376,37853958370,38390829284,41612054758,45907022056,120960507810025,129756600832234,116561923903723,116561923379436,129757137703149,120959970414830,120959969890543,129756063437040,411265404080369,411265403556082,391706724319651455163306227,394124871286943072905269492,33945864629959086248181,191337842970870,200133935993079,186939257491704,472847183614201,481643276636410,468448598135035,226526510551292,235322603573501,222127925072126,508035851194623,516831944216832,503637265715457,2525699939344351588937154498818,101210296580,110874169605,37635807919851809476873,93181881081063554290827707446968378520659747344652,2079965361398734984301899256078,111947714831,110337102096,111947911441,102821105938,110876397843,114094936340,25475964284228668315065503156441367,473913975381508598435877144,494455678061052546466844954,24339961177119318538449310005235996,23041778044314926414897535674814750,2416735834053376898483818205471,302263925118842132289786144,22068380863841420033864592079065377,295012731600610359648588067,2476152119350389026210031046949,2139382855178826834701491671334,113021456679,82956423464,2981099858849717077200128315689,116241895722,24989077512599129068293972283920686,2416744296976998214624686018864,696978715322273227600487835345310192374066,696978715322273208257674721511243397075251,696978715322273219138007043993107734237494,5709682305685905030576451060872606052309700919,291385511383846930658562361,36750364204313750999355,20771653705709708026163038458679612,295010370147117758516138302,278084965896596592349352256,2228553225847193157073919119682,3268312835528038054057002471748,291386101679666085457367366,84567363912,116242747722,2416750342639168027681126224203,102286266700,113023684941,102284235086,110874038607,101210362192,112486945105,1709784646780773366659653855012440492937555,113021522260,83493359957,478750269027835068952154454,484784271504135513069195608,3723878398533872666537954611545,3070237586602510439716137668954,101211738460,3773396000105323967912179667293,113022505311,102285087072,2535609513438380717716632736097,37783417958417406103908,8600633083084024076584563507335530,470287788290532664729211246,20771653705709708188292620749050226,470277161668759962972721523,67797605706495997883648211980384342391,84567036281,3070244840157428127491185906042,233348806820012627285971323,309522645683402684265075068,3723877189608053071708579172734,102823268735,461828407236833154376339841,3763492480381354750471275680132,10304702164991478401066422056653189,111948763526,84416120145519759251544258980620276107,3050424501049752422387882791308,37783526058004213338510,3773395998924588214412358717841,111950074258,4129922732009881355041239863699,102284038548,3773381483992414502928971338133,25151356591633120091278263918104984,3783299521305122734857978089881,3525801946881099906468214346140,25475964356764217491936660864536990,4169529558678970041954773569952,83493556641,80427705397134307985614786269803123107,114095002020,102820975014,3723878399419406515654096589223,85080734083956028188793194526220095912,101211345322,297430878405763610013012395,3050428136091370625695795515820,3773381483992360453135567819181,309522645665335495506235825,2535609513438380695726400180658,24339961177118580650671964993720755,10304078169458791172989369094705588,309522645611292299977789878,1822452069906183584195434549687,302266581756288516842918328,309522645611314291016176057,2535609513438380717717438042554,309522645593277903078920636,555392668548685884668290331002590109766078,24339961175909654795021939850645952,23204007592449161808782309384982978,101212262853,25151356598886822673028004585443782,3070237586602492414317411733960,24501695551654658545891650421952969,30506011840789780536692814877725130,30830530399284500837764638853992907,5397395638355251557166957296275062692178432460,25151356598886822673028006196384205,24989077542822864908519858592584142,70456386216624323759461067773664432594,23041728506159402222755218484400595,111946928596,115170382293,461828554846790351815905751,3367340786149004507199608328664,24989077512599129068282977166987738,4549820300882864086125389451255992195477541339,3783298311641415349487571767773,30992789678531565930457468298039775,30830520495764186554687255288386017,116242420194,30506011840789780536677421177147876,479948568225676996370371046,70452816175774495827795735522111001065,24989077512599129068293976579412458,114741616916614465504853168477511819004349599355387,479958604479581744309408253,400169500385016218778800638,88862855679]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 29470437771488633023601072513334415258633472957700668679568136950754694837591719823743431014365674000311089484433363392137847368051725424832744840077592372110939363252538138571880261729898560572564228297693836278901286836696754323394737191738290357359061698340898952126016745810684931718454802027253556601952148318604064928461813427900537318818296829272349846672349288382821393368100064419521145000535757110492178493158266932209873058850518789482543181314389850099707768687299256029762238082016147813199847090568361976613628690975202580405479475081437965935589170954038514167571364025823165320282149171953587716627404028553098821432701832372714467081527451034697440644658246986591605575799101640807353912141205249460923695651000512804338158423940552203413855768413847427111018069106685414115660392204705169770753825981222636566597015028425743596369875407862159032890413954307033114335823069182462470673320335941056091574021341903924557245085054559872526388435183162008349899943695293400753824593498253337659928174858312671618589831002307621695291475125150339956758479043715294245028346998472569975881284669684595629573254027279117880511356523721763069294264674219066024436383468828930101289226236956121801088618650650423259240712649727293088946983339581867282674223062389414497029989694427450169911085299364100153603390575520982239168150780434788848869271054179341230112340434109552896029032786979654836053624283637765959713626941944322177806308872577885427880326209956048776466626849979571253015286027064527831333787543292217265292548707144770056384015045326838148671395676493465706602379371466305607392205986598807925100810495308426537574452543508720917714219967652417291374175970260473978346440517507921651744494837838282579281716584265006640599149377761369519243026412054108915569826718970454831333743637259073371715228679773793962230699008156892074316610718633681482796095043797803459226922593173553894640194655027321885995844798076364345018069365581932385066108838992910523825980055117921131356044181255258662284671279575887283835347914286173308394391327975887307127572197391882891125771892534513232589353027982099628288671504932142753321019165363367275162768119990419786870308979190622530277126888343028607429562746450346835600902645885224994620601165620733435659235696077330622237191838082679948638246291832746083410349829086941428112447557339819485454765171575396709680042140903090110906866974969782451751506632097885397835667809729171098862025002525848957757190815506003315745343961227073942313744794028781983891981769439684521256341213475879287160218892363759799046851304852672906451385124025780300019653042061691606203024046107822714796356339579323314750879120064133998705664805166412896574844106966330023280926099293221023659488186185640173462212194870507297531257265882668473353753677984528240531365002064964986711508408234862943902253326211975009280657847508949055840871351937943454875532124558987503191484711815883880138376676249392989166150262319757987408239134498181153144030953986145320932147172955905967693141006489117682554558554912446796916012329964078260110777261900856537426806124706088710491751659827566348442359074492016211073100746247031496580800646435317285907134164019549835757943646391247512050252143438990659947623786091604746364966126295148741051372514574011995345098297136207958832823886279082546509640434487262490701248124069573986630077189465536086195680821449985126489932352772527250485990175953645395093753317913876708888264326599363703727935138099905292721404347701225770014396396089378452464621767104844771280953030630442380354742699358991893096417255034601628743473028555648946499082896328132934914430718990662611319064462704405122026704756340314680824503598014182481411452430870878409030074446628967792896893330550403027620841095010760215640413831332106902949834848942104904808287561032855709149103734910225242965809029126767092792161538600959027106820778794054007242561893980015765212738747252621939617887683178428845321106749301300006627290253202610612815774759448540383874626610521041982053206152709916148792736975272444881369207443313623063774997428851409710518104757251686636301849890452671674544298249039577366319792537314214176619088553835863420917398663756592759310455005707964223838983864338953756251040799042718106433408204802)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [70457359891139638563532955323616924161,115168023042,3050424501049680358194627777029,696982703006230821012279327862065770959366,24339961175909507221069350174233095,116242682378,696981374102832883206426034759960264086027,3080135061992547499192057729548,5397411943328352264340736648421506170493899278,3773381483992360453135567295002,3733781919438559667073520112156,30830530399284500837764636974944800,461828407164757958756635173,3783299521304960605267365433895,114097164840,115168154153,27585315141253940271372237661835819,101209379372,261155133526676654000935481,276870283918123871910335061,30830530399284500837703066202313302,30506011840789780536651033703387735,116242879066,25475914766626949163759140548285019,3109858930269051490465220039262,3070244839271966393151471260258,3763491271455481050854660674147,3763492480676610742045980365412,3080101211478870072072065389157,3060299007143878265344639767143,82955506281,3783299521305122776637540635246,3783299521305122741453168022127,3773352469772257303688145932913,115169989234,3773381488715303467134850044532,84567298678,379621450313938518376616567,3119739471842978618173022409336,696981374102783336583550534367036677165689,25475914764209097614608468057952891,30506011840789780536677421714019096,85080734083956028483959120700346536793,11419353697741861658958486029518413550294045554,3109780340941191465814249509749,3763604910925408868345191469942,22717170333585490824875045145940855,111947453304,162184964378319173067663356096038966137,374776154674522877107835771,2476177510334501825987165655933,30506011840789485334737843195188095,114094019456,110873252737,109799773058,461828554846790343225611139,2047364698541441415171450070722069500924806,3000909317625070300434263118727,5397335743342004957008384139956039195459457928,23041728506159402222755220095013769,29207779150485870011063814801494923,571731539559820266956078559138598772413326,3451287889962981713864916832566120986851023141810315288535854036456337,34831632655246777521043,25475944477188039748974511996179348,3050424501049698372594478257046,162185288738393533331874391573643826073,374784861591768861665694619,3070233959382329738058779628444,3723874771756413842441370375070,3733767407458171298338078069663,287123632921345234632269049637967238050,189424401348636873194902144500269454248,30830530401702795198825277953577897,489630011036498777707058091,3723878398533908756912188167085,3783299521305122770042350179246,9317956058027188911068416241286539404453251273538647954358,32470161148251430589368,379620269776376397172642746,37192743583977506771900,37192743713720954688447,3783299521304906568672933286848,2228553227175809090343743525825,114096772034,23909826915584906826692,302267467254038449236808646,4576057476125529032,29856974733472189105270564448539593,35420667275173707649995,26861378024972473799629,23909718829193849738191,499305255254843856231797712,34684040540910610682834,33059484033738884518868,2476113429001218344082526770133,32321614270791040504791,696981373615698460698393135481845781009369,3763492480381300700669818606555,304684727102000548824912861,37191554706249824998367,37486702611429177889761,27451565702741574980579,436437274973455094019986404,470287197922664710911759334,84416120135610189732794082226214835176,680637185043761743939122031412482794525673,30506011840789780536690616122512362,33060384698677232178156,30507259758095331026126583596061677,374785156793719442012574703,6277856096043270713082573637624072257694739999006295495664,51428197156742117422448702702992170229478823180864145243935729,51428246232528617568863032290235486483332524312440367878935538,51428197156753080022936731922838136826376259249610097619014643,15543241092695471528520308400418126782618639684803293826706825028355513482966592033780,6277856101525195274516902874090037790384567994456185934837,6277865082087381263582609506182413623764653025247679386614,6277856094581590648012010991495193477576228859231111648247,51428197108856747650617422848555276706762371093644143153026040,51428197159744042900639860473703986168479777867576236970775545,51428246232522770848602763997437402253617738418794338784547834,421299791328815554477976770549300332774028015657668741013310182395,51428197126813487294561767381313479411860483255240804190032892,421299791328815554478378145845267262864435629260553247391116596221,51428197183688189065218046425758815291806169112074709370573823]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3841564865146513912725414377648950000037534751159333621526808927510601417573565397372896040055736721565063240135249356796056548061883107290073015847683513861558869551649426429344952489420697058788830102604550545913936661146544049521505582516509985248363918054157900091632781208807579806604403859131799348671201314485833710254354843961207783116361006823201892671449999040645571282255683248366568700658477622023036079078996276602114942895125531663169934698218407976041578919731410898437026604207879919317757509106878684883568337814690352112911872804159134741097775919137030964199319040893419694322019599874734474814546566870857356276986221760137747676851578847737354860068061682680557459712401229043571479041252871717700556797794076043597607998230772602770960562170223961105479419997834185327717842749282445759854264561391986143052702954691180601717291152344610157025522789644871335430501112339025122240326220715863561729975364442778297701831877209621358590793671202962232467888405733678240239568989566055059836493171970602748738159940915738675941131538421229288891077921224745618123585628733646101424101696979324635314054249130696673202768861080807876952506376794177797234084930456877782384755494892985851177581283774203142274804026611072327515687080625303119009784771835576292429138385581244721970603365481827852178872188288232976945467869499217209505596389014077977766937381653223338778698532541654348300196452112149112033403397175322973799714680140864928590134667476526269938112053763376613126853269019460424360600955862606647739656053350889402392561406640102709804231580418032153406710730196140544389366317890991075476962648057227620255283136234985148613475077656935677318172624656663609593530102017836334513310367362093601155778061337038001750422328639130577994173403924090507704535129854839379360873168906648414330676839235130357616012848651889740403086069513995686391192285391308116442875968835813655032306810277616418982068736080922127463637416870157041851292348132212908795623376655481761049083300520775945226303817623138452873258721758865265580703720705291782418118064691267784020914898555651564279367618571852930481700899284447198148779604396385114197517242681538207849046791768310214066706674353680574116703876587438377492601458308819671953946368343595863672641319555308528562760464383969060894313703663701701880366916773570024572140313979165826288263683418924700925859180855236850473360254654024290748464106456635494759025647813227035511446867034636703622525836458892314255171862797156595411198386033145958163457818065102448756505262681708736144672436408552484506292339096409711227156781336152042474957930267390716581225367690397076315749757459563896853068594380778589747574597035369510033933200016477921605462693315495947445792021453703319820953455805944203582758883538906802074003983013116265474055975891196441778565192246533057178936936240223548851223965902522338649466860048208354450651472147859065623211913187037330934979139645614120352854057273543529146688502163098422869393884373103032788674319717656366439311382009895543916040353071923060380860498988238421530752615401142829248383560704654025156513699758826612624945133247621546539992237157575979573523232210620438808021888927496526733459651298879947940430459507068635295786166850248816574009778829564203999384989377871468305737748932409477760293505306750049679011617353908481)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [32173968282603196322816,32174472685761461818369,27451890065298370401282,31584104809011551474691,30108185147923906335748,31584104822205691008005,406215605132538870822867974,340930363831959589640279047,336094069753274360757031944,319167042423477278177629193,355439244338615427194229770,423142632912737698654917643,423138205676134613663028236,308303831273901293110203406,253902021312832249476518928,3723878398533872701722058200081,379621450313938522672108562,374785746963422407639733267,9817835131486121562256441344726036,10304702164991478365028828407665685,10385831797357913579243797868581910,1257819624170995367112986006551,3763491271455481050856539722776,3723878398533872686328894493721,3109856503562975099229216085018,67796956609947007405797159546214552603,85080734083975376461891013451033646114,493256788495342665231176739,493257378863210619048629284,493255017607924786206938149,483583611051007752809288742,4120007117861997082942353642535,4278463445251997265129083442216,4090253029095270880087980479530,4090272371908672979719595070508,4090301392622498481251604567086,4090301396164705704361229620272,4209143638755366494641562391602,115167761459,115168220212,4248709354123799555275068380214,105504412727,475112864947218479671546937,475123491568991181428036667,484794898125908214825686077,109799248958,109798986815,109799183424,6277856096043270713082573637624072257695046243780956689473,6277856096043270713082573637624072257694902128592880833602,6277856096043270713082573637624072257694649927013748085827,6277856096043270713082573637624072258728081926307201061956,6277856096043270713082573637624072257694433743219605214277,6277856096043270713082573637624072257694830070998842905670,6277856096043270713082573637624074677465164871103608951879,6277856096043270713082573637624072257694685955810767049800,51428197156751252432124664476571331284345067144424588247209035,6277856096043270713082573637624072257694487797427162747980,51428197138786473681572443239416429661314944907122963685708877,30255578934535570723919,34682797512225863111760,4863988760683451475,4863953572553266262,766339853645174942599110509090751427260220684971447385,421299791353326505858871273420421234069174617971976131542456636509,19797969280834683930489893802906720,51428197016053949479091513676028897866171854906949400425600100,3070237586602510439716138194021,2525695107773648276458404779111,4576066273292424298,51428197138781357935192723604304567835471951523204437066290284,4090300178973663786233016554605,30831778316589461103425851427263600,28272950374823258320128755319219721404318697184584876658172291646669460593,37192960029468036306035,167502525477800362327216208234809529462,3451287887552108708959034382130139752260009114659537787787858620879992,302267467019820483630142587,26861594155954623845501,696978715322273227600782983254887592301695,268409573888093161519682689,304684876135376720401667202,51428197016053949479080624640287427835341026919511583842768006,3451292827682004348207409784425823697475713757406886967074717188134025,3070273862641348312204681221258,264782796933714012697236620,308303831273901288814613645,22068053988433240810523809204868238,51428197183688189422051747673731725618039317449324126631793808,208709403989753979929430320979849417873,277154422952952319775224271699651990677,250569863037254002317148130494045099158,37191446432920582395032,309522645611320888891643034,277153854956322717085961296525457659039,85080409565402373451361176314947867817,2535573237251068093547833758890,2069153403604909313644324564816465576989867,10304612958346393861710747389564078,28485213877015359722676,25232525848965277569521101042521269,1248192556024252897748193200871352530198125431272707267,84416120135610191503717550895980778693,304682365432396758633714886,3842681951956134581177951196359,3109856503120181183861853426890,24989077562165678022353925388539083,37192005138780329481422,82955900111,3060299007143878265346250642640,82955769041,3060328028448395935792596391123,2228553227175809090344280790228,3109858921414632362678089487573,27599608148458812937431,19148892559436573398894741836928216,317309547632615659758158690172641915485339541842367709,3050424501049698372588841571551,1125473186273193690495435806302118689965776031868654829,309522645611320897482626287,380168002392596665094567311982422365111180523290694902,2069121502376488532258625379062502541661435,6277856095678385974589394289132418989457532639534319834365,85080896432399607344587011642351162627,30830530399284058115906867945706756,45677323562231731524274072920384882694458347558151,2535609509748491449034037269768,17039685887048791119097532441885587752400950539,156867727846910454503139608633998447884,5397357526731373475494443725714463767805498637,295012731672674566862411022,307100217558019175858738449,2436538037945628872629344212244,220047522958479643224249621,9219876341950091980864253169760998125520922311851398796567,28272950391283526932467045829343784573939337938912000267574997387333768472,3451287887954014844554562544109478803751496809856511137372882639426847,309522645467177112707241249,3451287884337791186888361650969264463305886143971420275480512735909156,421299789955528921736494799614731212033800359516316839198947185959,277154422952952319775224271699652515114,20447154954256206821151155791467822,309522645467170511610942769,696981374102832883206426034821534257517880,13955308070362652726132898336478521,309522645683378491520423226,10225193418219527299371861103900852836386578946086748230991,3783299521305176813237878625616,28042438110221288936786,27156489905753658496341,696978715159984189434856885181354175927640,168822178809387606603971444087015478618,80427705397134307838004756502717175132,3060342538067204693540858631519,696981373615926269470915442552304879703394,83086567571750389445472678567690540387,28272950378119892625304125884555963861851806441536913336523142153530676580,295009779833293012843763047,33208084954392925541737,30830530399283615249898728347047274,67797605706495997293460516603259196780,696981374102832883207163850479713117705581,46408252830419566654218266078323753369459834951045,3451292827682004303304232586981461477063614029152828357490684777371014,85080734113695610434880810926968804745,696981374021653717518250292483452142491022,22067737067318784428360186361943439,2228553227175538874366101296529,28272950391283527104115530987638828435763862132255752182737113917205157266,276876482852898333780481427,461828554846816746537981333,290175256083412164899935639,3050424501049752422387882268057,696981373615817302942164531988236096935323,31288488311733822854557,304684728399169200084915616,2693894148418124077380078540196,380830377250577804051322278,9367738265731277411833979673708073549715410738048250156456,2270449032992933821782380903406934020232625,35421784130496021435827,84415389364675969903850071763343513013,309522645232919560387007927,3892234614885201898028365321657,461828407020607583086941626,30830530401702795198851664353596859,24989077512599129068282974751069628,3050424501049698372593137063358,204710522983212065327374175346648454591,309522645611314290210870720,4050661917871631396599383659970,3050424501049698372587767829955,18243686561005654557808087485114705637470836168,80427868191265314913304215336900892109,51428197016053949479064286433890360661691337019057871929611726,85080734083981415483268999769270228432,1897368297448177663655884106078342835248547849581979687917715395925477036677305809,304682366206947704148235731,30830500685096632955806388292818388,28272950396220040996761501250271213274391555356149509705572807193487119833,51428197126816410476242390775394871913811662002467008102962650,3451287888757581982327134741220108375113471421424203159537161200113118,3451287886748713258593968226544880757659136087732640290768506362435039,421300394004147926794557906417111100667552623456693738518037042661,2535609513438380730910772794854,374785156793719442013099496,24989166711981803550128392893142507,24339485792427016597706669793252845,2227012519653604516969650643044061765899758,6277856101525150743805238132398955119329941043540961957363,30506011840789780536712614946051572,30506011840789780536712617361970677,51428197156753080022953065476450341872622501230766822493165046,24989127097901136677734560738088439,658843159579349969531205120253056537892347,577178715886279451109385750502753301632509,85080896432393560500852723380489983486,3050424501049698376993331090943]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 400086803092880179090731538953751224756649678733412345791015201697774094825755235259136611802872355327347830050762529997473687166525809581654073662662918863306736205876023853529070565932172382193022576763847036149014187314237517630286428085545318382153491384007544488327553659011856211349349254898135593685987935023751121365005227362774493826849863939330021556906222302822219451133145379865702002308956335091913632544528522916182273900460450234393831329273313885143136409959733418002027973527174108135244117246177877410823705962086661479917062688427858847425602723065203476060479604750044117462432530224854636304844948673270672546006577687530595307484055691394204048569327160726030920108604193676640496725501374216784289563785770739717743214002525136653943389842652635633132332585728833511420754652193930426050436377334929730944213697620700891715954340676122083249620031133967683175941762968747833714451391103832804486538930806537898240802859189807184750073726960219267854335952689520419734734525946462512124246745965044892910070564009557485604150479268618680020677377742889070833958923472326867306204416341469561986888885641665549837262082835522653848078349031553045551996977735171385282408265059910434796979721683582741108274799487304263425345139767725477641918656426896056515229297903107579453378910543240572226131034241227469794466234174836222268774998378185678505847416693637236971390944091026166478170607763305800312963354184101197258567328234360292553640862780581883241892684931520289381626547663777981027769149765507230588063333495772942040705002565099569384425841338921366439113165141583241473426386037818140381621389640248858616559466289045424705754413821321206575318257010658842495599586477142084961480730436509157827580361968014568894690889092504560235552239950365782934120628897001088349859481549207410478975277773445474750681280294374123685634967636739006475509879863286826445658832094682677159275285529554893079449198492938002980418845321668465583352677452722516471500110627941901515178236335936475298010295133719937124469886646702290810817306492329906006789335588423948249868619501901032118133446620541525080900174415173950900501229730584396391994070542833734040690622096731511394836612142764548200950379700923420399762994715549506585818898213014959984004260083436100383684019253576065119720573427646241466250204273599612521109744176556527522788147339711367325000369081396845637671720478256196823748035357176218872474679423868949313161152554269147732144517404219981777914336804618071281222612782960620902286892247022457189652005579865932351977214235865781845773522278420828552507910628558455680023093820519860708650839346935636898534742175342603768281174416330573428812532585839628192803678614028898680396063142752736993717774995003447912185665723323184458108699719626686070029060217570627156814884144783701726977011682213994014484925269830698734964245593525425544696143765609466034836232253817721582864882355398807917124201370353410690937883940380121508875648567616620157535508942592093505341923545858701157223926802438775810819639804887924050929830109484993112254962367808364007685156653649641115769127706774161522825948513733943046188498946007712946462141266178227664352197712677669932360938952746687070594365048777484050561197100719286111340852482269741851351546758913737477299200040950992613559976490139783731634690352666988298397491198613088032897204307437725437395564532330670141234303693581934085568798013350470562714622450957517274878858425409063165501716425474698480807696452075955722737114157521206154396534266093035310004216064238267522492851199041273068384778797240267373276584646507062635655382263040529661631686648242724338866263715776807056120042195088806848216225049303538565667456781951552653982697442)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [308309291618259886177228291,696981374102783336583550101968689448752644,3070233959825051595825124316677,51428197016053949479064286433890449807881570747887789748688391,6277856081061273129768589652574506916415022213884227229192,44214974365898902536844484252674918008472383723018,74445287386268799915788224592718534155,2416735833167915194939288622604,2535609513438380717724418381325,24989077542822864908519858592716302,297428369414349415783274000,23041778062448813709110373809427985,23041728506159402168703226862933523,10304612959555172107361790160672276,549962108707949380422198944963818795701787,2476146074573608863498371044894,238184952586128548187149855,2228552017806835285576793921057,421299791328821545173589565216328979768564933304650817058610255396,31288416254140858668581,29856974740725743968868964479964711,6277856101524570929874594206932290606068845905050097849897,6277856101525195454185992608345546499046360718429801584170,302267762492004611255801387,287123389492809862122088621124454454828,30992779768966032055331598674662957,3783451845220452324605416937008,3351078359224915506,3070166259093691409269766526515,36159653829664943248949,295010370201167567222085174,26861197825991664899640,421299791328815554477842927960502527909038772022009686714973066811,3723878398533872664338930374205,3763492480381300654490330502724,3451287889561124576216674267121738301433562500227174866653804194600517,1911583752734730963988171494982,307088411101201899805120071,3451287889560952927732245920053373916494128614042040307720847214941768,30506011840789485118536473778624073,33507511276721658901699567054591562,277154422952952316381023362137094788684,256319135028193776497268302,2535609513438380711118757664335,3644650234838800546445638768209,10304058361208794047365393947498069,4090301392622498481252409874011,30506011840789780536712614140745308,3109856503120181183866148918877,253908023169185270478725872963636598370,24339961177119318538453712347698788,22717170333585490806856248589948640,30506011840789485334676270543050616,3723878398533872664346716018554,6277865082086399992674937903914828782156148793697669650304,205375867702510262222590531748359706559,696981374021653689706463115368837812099057,51428197180698687242941334852692571716107644124137119104538619,362693684952237913229596669,24989127097900103606012242358474750,31804016711436112624965409342429183]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 178469913729913989941817439353493948024729796799229558285575129613720503586701176336946188062036919746707018252594545516987617144664130952053278311401513469268887257094827666325174860659549132175991471975680952935283345847010549437535400404012447863879261288294797835392521074237947133582132760020361005159406766743254748659315240945594784613797883800464019356216462154596999282984908339977953363271606422920320801561397364143587122435786032959358529019909786206634437023172447157262971490463828769920398521013956114595032554592608899737962837064812147818577332877769947253728993740197721476604381625965076438112577084999731482025655615856516450947319794358498536458063305427552189236398473276269178092807745704657055953266129105948957572813851242801508683734549634883614141668669737876620326870056962087292660154544538780173641343946010099734176397823629164165365193824967709942685856133405940945501809775008487983678998523492005579652473088945148781993661273363562567858326149466669546420720877774836438372065039847273807910419747592900005525302363461629924271907728119924215711324195664636979512986364054816770408112626486601942067294782839717390607432847513031829034548287827084095235570792718197220282619607227468431491236313485252124756886862713971511362367681511180184597633843422130254790460992712555720832093808562025149023419345755040736344223399452010647958837157706509662945132459773087828781925177369324939918834523917241216834377077033480008405207986602672202405371400104864335199969771521935465906113538610179713437646979112480434577225590918573776909992759978714228581094932592119461079972111554878949380981155090858398247437879600124837007532036074703281507396393707091394453482460358620474787071838851826227166814575440426334487130118715397322834101905008517322230237749290591261016406745820337691719712457537818215323272724784437142225460765663180102391575218947812120601967199641593365396280048550013630563846656805348754858023630038225659794281449003456826622507175525772028804974009176471618525493742854405501072371478126019299000798454583591142801310327560158397666753744851618544342092723630730827242953255416513453654195058326990857545421805420977340468822329458753531622413824791358485242115451810847515367943977598160036643796992495961699725142581343628285422982237284010341503121397443301872781268178588033569030857035157931554614627233301669488243716381202556770844078701052154309806944346679126469704084761782704707685742792664844346344002341510138261157593214916859037697505975524091303596673704863609036328824130557761723745318812024244880798877597616882634294019056984431561181800277225569179072672087277480726185113858471285265031977679398205056063503505395740583288716751106708832593349943186339382092155256486453526028293243478956978476757708888345621805744775620125288002001931546273218379966622903901501745286021169755569665469088985660694502229035956635681363735207739594798316769464826365637505330837016616577293212685797062901712987631943367459108236738820159682999761527127229151654361799057645493897825064038433426)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37192960029470452226050,3060260317385525874907511396355,51428270752457636620060914571918811595289121854781286596122630,37635411574486292731911,309522645467177113512548360,421299791255246791243275980523898779346421335105654168432454309897,379621155166037737070303242,3763491271455481086039033288715,3050424500459348501442420971532,291385954105702490733385743,272040041236183747312162832,3763492480381300689674702592018,233347625940143951204358164,3050435389646198234874783766549,2971186666095715317053902723094,2337507670653596717376547756056,421300394004150915930692454465510434211866946917817637689970300953,421299791010011577704414373060239111786071387921667152331572680730,10142403268035936211596754684385307,51428270752457270352425763950458219736815629316526313798539292,3723869935610413561351290263581,33832327020624062058221593986766878,3783298311641415384663353432095,10304702164991478743359784409110560,20608176124192823071773857920718881,85080409585238430070539486083293157411,85080734133502647669245979159285241892,85080896363065285472934564519535351845,85080409565416877166995646704291878950,85080734083947566003203784101304637479,85080734083962073113039159651401111593,70456386216586847059251190246918002730,2080039781052617337283866620197561972004907,23041728506159402204740819974920236,2416744297419774144188359546925,3451287886547895015971734961438414957381779008979641939005850227742768,2139417916241367092773257386034,31584104815608889841715,18012899311112706976300097765578805,284121477454383237738666040,3070244840157428127491186432060,3733781915305984529824146790462,3050430553942991833952122869824,374785747035486605189781570,2525695107773648283055474546755,3783299521305050719057461844047,766339856143027195523006169051153864930775387304794194,308309291618191715114621013,24989077512598686202301223969527894,30830500677841897104142947675183192,309522645611292308568741977,30830530399283615339959725778704475,10385792183276066169276841876658271,379621450331966117467986016,24502408684908899866776931010025570,631635859755516942799583328910709858900068,32322569069099636365413,291385954105731089848113256,23041411559657060924858603296430191,2535609513438380717723344640112,421299791328815554478378265630641945015806889796482195144788580466,84416120086088964778120943507185506420,473913974660849086315436149,461842574390338157274929270,3644748160043960787232238344313,1897368297448177685050456654368057934229286408524075065928762339904785578668497025,631625224389681438486269991882342474848388,296215310965552139463989382,3842681952546502449131768649863,85080409565408413653186580194609895564,1238086336429879658643165321357,309522645521213707139389582,30830500685096632955806379701868687,4209054166732307195291261737204,3763488853013546046423588837623,1143522737516025074686765096888192571986740062317189368,76740610311775209225770364081886170601430213737395414565132537,22067737067318341706502417332705530,4090275999424091667344141687038,3723878398533872686337485445382,28272950307353151997979818211323680817322734304379208521933328362883913991,3109815400085126236027799542024,2773169452988929417928004311310,31073800423918366035704033978521872,25556985011725111680390381628725521,80427705902258575154819388652052060434,2786652447415694763693979633919855536025271678976968286349596780836673589545670931,84415795567535306647334745246839347479,28272950307353151997979818211323680814666955907823560252367761167324682520,28272950307353151997979818211323680814666306811274569774282521556021287193,3090490889574412460485429898582652606499910073082792646527963273321466130092726554,78947109280303958559128656375425062865841562596980229576726811,78143640258174463421357675329254481564580461100088833159076124,80554047324562948834670618467766225468363765590763022412028189,81960118113289565325769835298564742745578515638748495711213854,79549711046901079912456892160052998841795211148074306458261791,80554047324562948834670618467766225468371588019188551980325152,78143640258174463421357675329254481564588283528514362727373089,78947109280303958559128656375425062865849385025405759145023778,82160985368821939110212580560107388070885968584545815247329571,79750578302433453696899637421595644167102664093871625994377508,15543218807233911827691568292564534525537110966679557945553006775685874036127241017637,1897365577054920877403755895106404915391970737144269039226750235650743206047586600,28272950307353151997979818211591338770340260107268648612387079910079011142,5513815960264157785524337794868024580080869484407490674967297428494663,28272950307353151997979818211591338770340260146882730902663035218485778760,646734719224250028516381953027482439565121513745915581170226993481,28272950307353151997979818211323680817325736417951886128180616960604772682,5513815960264157785524337794868024580080869533974039629058031220889933,28272950307353151997979818211323680817326710092467198128059157349910387024,22828256849229371504181081161071456551119114862500316165388123205568760977380939602259,231612008917837021167450670788625317954773129280857073342893744368018778167636,231612008917837021167450670789356068773439908994359415946885772344429977475414,56377825827973983312215,3451287887551397523264613685926834218890558312522252002677646615386456,631625224389681438486269991888940349921628,3109849250008075445639590811998,85080409565408418080513299257983146335,631625222361400860412625312357990850500960,3451287879315570312253395777749472755696679610116052225013652136335713,696978715322273219141696518921839793052006,30506001937269466253635221984156009,3080108465919231488580385446250,31732093114755835894123,696978715159825730691829107295517210876268,28272950307353151997979818211323680813335050297212583685933648728899590510,4040782583748739252703300098416,85080409565408418080531313656492628338,79750578302433453696899637421595644167102664093895819276786036,2085376634133427448864734889298414429510011,3070215825937757376390993779069,29856974723800339790458168908749182,274490611761449387114373338842778409346,274490611761449387114373297056504289669,13827638161251022980858019092080544924147718534,222465965398034567656085895,37192960000856573122953,2535573241531253187990619429259,120972405078106359506470646418944858508,31436620943808122165646,28272950307353151997979818211502114008151341345813558315244695758211062159,696981374102832883207163850479713386207633,3451287883935786929670023506388727524789686992224232271097991882512787,631603954388920033909855359428586725710228,2535609513438434760912161184149,30830500685096632955806379433433494,696981374021653723562436668698828986784152,421299791010011578070681872093926363423920474341999833856643602841,421299791328779635883388282909698030004144377530920673364974147995,3090490889574412460485429898582652606410685310892900279866486107915458644692638122,2282725275054894681210598707162045761226273897865391705127230001876256652324444599,1897365577054920877403755895109399532469945438441664507202843199902894715826280902,355559865055523747204830705478525514183084266558120447209923182066514107734475,5298050819885056233606200959201136144917475444234498761682064080017868,28272950307354759058647670465405582987227893682712014107618852719541524945,376352562998642021924298706496976349919952752644144867338154014111119542229467,4169524714267747422169201940956,30830530399284500837716260341848544,3451287887954088452238684025163017304294895650783915156226259939924449,231612009470581751240722719681737662749551548773091334081547486304317994605027,28558900523671824005078462306884068,4090307432528581474008064793061,30992789678531565876379096182626790,3090490889574412460485429898582652606410685310891034139726625568483734056702515687,3451287888958522809615168364263678546217859897148043626644325212527080,3783299521305122723869572930026,380875691457417652162336922698349207842125150490743544569176874971480329492982,28272950307353151997979818211323680816660797901477962700263362727308827127,278652987677599448389965662495366601952747562616622919790209356514868240521720,127330048468860205692449327453492258484910177700710333853300321932314167366536474126391804,18700085453249697228477224609071469895037851327351247059116396389217627714265492429310,30830530399283615249898732911467007]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 20902817029091622794793364590937818164507597022223492160493442527930003559783334805240375485948308790245863314276993592140034085988497219723660663616260708452583239810698162795446079238806437972297701122136193322819077461999872580655526812281529686173628738032648674028287829246209110335033616584951597308866256606516997709844455153804936027429112271532839720747148373485886615110897164416757001474555684070090684901746820961931120601284336617021346834548643433321784174250276752124992175243293620808957626787521221006819501150129153852267853462515159144520540179943837391838418925800514795112003121159775293790169259318718599089279058556946245496647961995893833482909981899977151432195526808390544061081819687412414175514621393976675680507270957913502451055752150682547377575106383693320710231723876830587520668857956478040621026617939373796434290935358788326191757583587139363639693270222086180584017933820476697647076435920533043495259807537803422505350252569916561555043018211163965867724251711386410882983113589260286244766931040130946481861839128208758193893858769524233836566151768366752620158739719646367264726879412358423557179991050795638100767848784495142369882052323330031959149594152414831275289106555918178542246886670126750304694438305570429025519184997070444882256313310277995445998716616206782585830218144979495650602638749317293945257811306291613407433159131257625478690870059569844373531426870246491558791589299388145498788113553332443388919612042949706274900633676023404733412374800484037394236985759070932083815017044420922519370596542302300400426441902719839218421066603619958281801389895224124711917116844803830129043400780952753541199472622668530923007572828234141482087765035948411919495247018521675529523861583165055253919525370172273851821826629086435362659935835663048542516780586007619930645426434965432846013886525540607519699003524649813799224908564847691131019425616154592402526379607581369315264346951606121556297064540462133710683688757868645803114799378480125407713386319951316961896820370811015078439183217386504907835602664734055266272107932956604728521096091016247748877965192243185738119339285954050939782967565219051808017380430589145993226540592500828785782797795242971701398109162640607152918274851256056835309374283640132309940368977382873394249094187957259832094701866702390178306702020489146422400294364152765411465628862396444555317403558227617032119015117229363012295776344235902864968761288566001328701782848335955709814528852589150115201402598238169195552667912648655364962461518980727204343176157001134594177760930296014492422319918634307844274347011157033773135513592154999842382113123347085879726167156515597057458625172914353067972207722755617957372052734582468959332001472334855541919152378999657604508515598182781856242025380025149033146219977433598741665113003264936657255383822631520751539853227728012710666633473398471356071190627085243054672333134020351235793149190123095017638564324158114960425075494619451092877520500989843665055905694333857588851710343364564216994679674617353413102676822411081000273633517097364678777296701372732107191260539347005975952250924769548898777661538401965816129682527734610893657458078500802961054081655841334916924743661835342470010203387989007575276707565020415617494808303851742559210380669426876340625437691724661094300435278335405537629975525944930138291273566541844237056810630461255554568159805775057681735697097638240203528276422775568761731877192953763187224736279327212044741706939621383096374138431144054859721949822643923079542680845676987090133831156085490368346066820)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [84416120135610191503681513302331791874,162183666145628870042725544627421125127,374793864665728548914567707,3763488853013546011239216224796,766329987036974292854272794782492486034036903371414053,309522645521220304209156653,153688423269431306337840806245660375792010944478680479132501706411784514136265031069932080,1897365577054920877403755895109399532514574159403447591461134170320399783654791730,377257188668751521055350329416827710743491859239628190884450219712914875685427,2282725275054894681210598707162044664921612710858306525771042119850361812141939252,51428197144776803918995895148954969690776317831817472566270518,3050424500016482519689223510583,308307963849053923833485880,51428197183693304990036409378740471803687364477081054315452985,3723877189608053071699182918202,10385831803406084920546853709978171,85080734083975374691201793541521971772,80427705902258575154819395249121827389,33507134947786305012361049418701374,83086648750910034172654459451820644927,83086648750910034172654459452089145920,28272950307353151997979818211635940261402341118506303478241271944361220673,4090226434055945436083524835909,3451287887552010587336224756340865706420425162904195174941107076897351,10142353727456214069707093567740488,28272990844371381207900609294630452995477963792549861991346954243126499914,28272950307353151997979818211635940260737321353579528736984383078879402572,46493614679860553242472768884075814701862055579468346600863878073116990030,34015257284863213914790730285078930902435005202224477513453283985607301711,13872457459612087283829149018665199779519928913,37488107697127642929750,307094018911567440793737815,307090182457185464495020640,29856974740725743986920746115439210,10385831797360274762485232691190381,204720584266725862091659687610050845297,148888302667234980382955102089391020659,19797810801536522027416476220824181,3451287887551667275409265696042259437236585909480486608892832966679159,290169057346870848591141498,25477222246514202538200337923611261,3723878398533872721526152501912,180784176036588914836150370941794523804,51428246232528617568879365843847691529578766293597092753087135,25385530366486105660066,336095397918854265183115941,147561671156641343425593460808686705328,224887063087562125901208241,1372178030095919432084833139194510875663033,696982703574227486887171208517129172654778,304674692073253038131419836,421299791206171007300757420627044741712346626498108782575766641341,1802636564730466494972551666366,290167877674017455007472320,379621155166037741365795523,253903156500141167429844377892826782408,1897367392822129947051903534350440049343756844829267699898493597951756734891203274,1361291651836667374627295466815746541361868,3119760032585148303476044241617,27451854001304628009684,28272950360016128250775649269466433013227483942229848583092580666375314150,696981373615975817302716546431057334377192,24340010752750362258767647353641706,15416473547005324375427447540620038,680641838234371110710808651176867321649927,220045750791911906543573771,421300394004085053358023404005589193640566870982125313394768255762,307094019379952814336547604,290164630128293158298753814,304676167236309385425361690,2535534551182082530045391051547,766339853645207613029648297564405961477086337914542876,3109852876342722333381017639710,51428197016053949479064286433890360673780595215204163676281631,11330150738879433110087146291630748422657973027,37783526007417282206501,2535573241531181121590555876134,3060454968611312859006201895719,231612009308774351002981239555430162127702616281384785882041592757651320249131,3451292827681587422612942119660339535936128103812783775426505382468397,20690494345853826389068939088993071,696978715159984247469937072575483894733617,421300394004129966766758171187845637578588254970622824508733168434,28272950366597543338822516472638702787019830720223739251652026867446881077,2535609505025620461837903239993,1043088755285630914655487712428355057136713126171204363705076365609517363722587111133806238526,28272950384694076001645492191249541299565024547254660039538392779527199697,127330170322949368818134139858936654687129593746986773131569222298117379441037301186468829,15543233682000655373310682133072647022579091652403595154766642479536726419966404762623]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 14467535136853615179187837852250395727110534780661140721101373460580132379198079157764150814255345997040646499643863846138711517236853365478324153018535499970703234908904000618930113482773317587431410484936685682101673874583316257248222791732846469569810596336134988895389994285820550454617207253329154104831410317868097779175506211760811681092412107235311053439671867629819090381320932784866196484388316796960848485417739239241871291007764101096349281691860964072861329176661695373608390113080725373010683009782919187365812118536388678575144875757526884979638851017173072981982109072445194975753611074832746039642410536136439307796542345470258196078019581554572440599088596112560332046647560147364726173255826045488936325878111494583563694395317724973849656805921572736324671757073225251368500407507377058852654258830778019483042545467548080955218886539145614974084905712453004549087244486973439012156673960422788596857909232833087098517753650644717952692805708621132316670748082292302865303662567172299985851562204013950423256459935254236182306257085532732421223825941978706625381434732906559591541259239267926538112157776143612528816469375765499791188295191233067519515922210075021342034159221789639368615279813216078059100567072987821266516918938082905549969694019670144572340569532590474046081943678457196535554733099286953252815418657173932414392581538326711926201273374523845661426106101639057165354553568830369005484279224118842560007723860876104640895687907902000737765013643600334359667339948448630904504967500818157220859053175915166626544771577404880119021894953324085167153021202124481218573474136542536155787034473429938302215515207341551776972892668962109428775364179751729708315732744982468026635543216419699839878654457804975487961974711745150792340253760418361307656106110416910850229343703369755590507169186221777772519110000119764866789265579311195773823974515430833288991384973131819732653240195735031298142124735036906584619763821245990166464788389680914811496371873049233267461744925269337011151632119050222063652059420881248072232008891564018831728111699810960957554180463876392143497775382216102802056566052797785991092687983545352474018103945342415351469341344577183054930600973115247775092796214961083926912582769893731276428894340828835286408026473871827305156531408144353479916488880374772040123651139799349707505624305697402472131564619823001413766679265162627555329094745551207588590974216942474267750804330963172246843719105823304742214713709921967455841765086036131703816637112264172295765599389398884530501609064141979211084722055221094410738394885336849933957839119251556330157257611331142295519046665525739766625921285343036455737807582696651052824613459017251815435340891951715148936099413115276569767755134001135484769901464846010955771129816752603644925165584676997680771029665406891037322454080782042566117344367132490037164596805268966481543973729995447936217745206143582955470851443454274168210885298168339383497211378729693496071958990825292360463834673739171020097202677826919792655883283409665559532742331218964466383608813958888556100234544985388651922223472170773761728699307035519346182802456299111268016655377165219809814259534305327449773700886465200966188623281207869964587189858082718202545841051776280797519942856313759764015385328560803833166)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421300394004055129112489697387289842571485241916050264662560382110,421300394004147927160647135606144316274277601834509334200582839455,51428197016056141954587634440416765232489634505651985820589221,421299791206171006935248146930107531182079171329237479286153845930,27451890065298370501803,187009080108887011362251416871497372078741506492861679128766923945503652526406622674885806,51428270752457271333832784568828813177351758340603659532541103,3723878398533872699523302988976,3451292827682004303304232586981461477063534797363536634309203709303985,37191987073785223617717,3451287886547895015970638344566794505929240361170314417871216547896502,167502525319324692124102191981284433081,276877220794718876200475834,1350402616338675437877422097699664854391998,51428197138789032067772006738138847757006805395512798687698112,3090490889574412460485429898582652606410685310892900468055133334396230085296463052,167500902053037218888144723275114093776,24340010751541436493220407257996498,2971186667128732985183248456916,74445287366444833145047757908405853397,15543218807234132750987699509994078383201891243033393243265824195760273574722251660511,51428270752461288991312029565809550949278725178109287206362337,9817617254039059761327089031879909,6277865082086399992674937903914828782156184822494688615821,309518217960358054099688847,31584104822205691108762,6277856092753776904708518449073931239639470399613264338429,93546140995724400983187597019347227299076769652222,421299791132635172063633157718877224293194518052993815305723977215]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 25996405416751199752926807609253937059681251098166020121565065894085948258333737616701786884636511421221649690886860483034012051048174901805091591957869579959225216802903934170838630861379497336288151297418762380417343248570785609896678362200471183692960116481394619658211185384983753556298232958565388306833996537601472980956703495671323230861617742918121863290119737670652501313906383695618612341449571089333342021890852974456561272259963328060903644098513610810517668239003942836002771055213576825185160800299283538490629746922472798189750944748208211869630914656456241815352379784236817871887306526840638140355274618412981479153722169464836701365692664633562882887665559162576761510270799852509472330276786042492369033993098130355496535898700616349553289769393645819818972446310192909810027884488654147179032962720586786966465466453349367876261312945040010895121630212071603172342495898638572628323605916784133686371180993134638162975729797401909357570879736028353421470356540387552968459095429106253805930389178264943607883613043445304419296980312676146214533341785854965835789518517829347875980008215258782769602267187338721632056419891958715033747930719957188291510439687835527897506363966082521480506747369740174777845550712797080942000610505488836454352113803851457870533007846664170901422343170863731717085655566057212518147210249786997384051704898110793016539333029484324796598880639325330234439245424959787260700085747846610137988304815414886799487524304989011526377594274107769130589543428248537109859427439835171163491117947804765063355179197840148257701119026983568227644255698974260900121413031631159616688290703902725050562882920882552320244134055688088001704178670758014897514589755146776760579424057563215725469193406815059820920657627117015132309689788360425592486354924861163753688954338897066065609161060447921943339765733259434587266064000726210681841504702630172985792035679386403433958016902084137950039218663672042175747160409226310908312766707479908290215392117756689405172124855250671678299645756305485440195754478269922763248406591478774626277924830854621847434673464792820242712582395883805940722716060811140423887324970255911617855708191475684864975922710334968983836549968120656027575255509754762284477543884445654000706783946881491060978377336569446526866367961722186882412849589053811437761549968866956872002649004151663422684860496719455107513661335707245174010997048998385857952478993191219840962652568326388585376548431953283718468566568031834146016246995063440154746926872875175037936660273769471125571295941389302294915893303783591318985336109769933331786249468478025522969966365506705690273230474750403906249365805741174286508310621211485073510239123688250715323774066399724094799689657271054721756005061605763044748720104688255536425199326011756249568333919660528920019355218996545086015017616033216365155955653828521400278708014626876053141020447215261368083921126949946527670136384056453052029348579249885)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [85080896432393559910628975008767974914,6277856081061540793164791926478021805312486039842452807416,2535609505025620501427032956665,3080137487223749159026731196154,231612008917837021167450670788625317954775123041790427270233223384185450995469,85080409565408418376039506800398016272,421300394003989270559842239286983921200979015314630609731820331007]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 15265860095885265402030296431298189912242811196328967366408938060211736794415976161601233203055595131995015886111718603445198883265742481426243886176565270527041199838784274638048877347771774354374079534033073560095063593715375015252747819294995173235739276090101791579917474274561434984470354320035990997692921739241618228121205799561793390560794853340062881728363552358346724499720064604407303204675834160675327716975964647181660180266079519792617675612547375046636388948027749681875597801058192362839429974963522616362513271875161731710197862704544318905908897599473923311385156074294854853436269215798535438266354523212283342085718872167455660647386736440509511535099311259831166646424723473661160661418886210922245211577261073155415101073852786625384399722596435690867614378942001432478994139869411637854408301520636009989734317973895257250018078619949484753881190015063910663963216849217743371527780650866223411495169178484092422693070504608287591203135117589622958318196499751470551904347476088148001299641597002481288713950837621153051598885912781863585615416313692599444925792571921251649833788294694448086489579083930708616409380476254964473996905282419508629711947204444739693663155268388900597950558178556897222027814349326903371507276924819976632186337953731579819552526981129456882471125973351450919497732658071665279083886283353120449701446801143968647173956029974852028063232304225125148521605880976109367174710135913287756703823809171447490208253284107528471388685407295827716150511670154651127013780094353061348283376271173642642727413111020348639294194987371826815730563791008024424995491189233885207507144439673433468520971059653895427301155520507788519310423320332892902603578092610380374594624223065997272765900997999898746805524752702159593626730826695312322946811242287882247005705066876674432701140756647800115346008086563845667735342136618351694082432504281970268717341991451004098347860911635972944764392018021693024272162713465180699274789450562366431816670326288607509988106022051590601261655716762350098803366650486276684915387226668647357960694351726101259586167478045278273927912055413110252264420332781354126250018290924933270700065562739605256393019409979049421285222828162783850315108675239442759535256230809340312280186869049204452835774454178112626186240365172608575029802453600365921063989287468960444555158929209794971211048008194446481504868719479982831214452394310092249915382081589936293704034279864436285179591000349569939958220887281799896514516225018828953288046081087205717650001533268826364802925074452171207360338831622414430894723480620634082626998240366604414545044486874787930768300943738402399985285474713258182689456494492146827765655726044405147215599156943675375985951276215727998480190542859167895994068975663714545720445803926187904965827284525104646590)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [766339853645207613029648327287056162522359226166550670,3451287879315570312253395777765809633514817803428596064876753603141776,304684728399063645894779026,10142403268033574271748376997175444,85080734083981415483359071761817641109,37488324114002411823256,6277856081061540765940873344777437162169144837115720933530,51428270752451788740025761740057281239849032184294120925864203,93547345415674757449908239448336672221642001621278,766339853645207613029891765719901553982657589145739563,6277856081061540765940873344777437162169144837115720933677,93547345415674757449908239448336672221642001621294,3763488852275622205091547619631,24502240263407897550874485151179056,421299789955531914891981901335893897088592025942717721670210724204,83086567571731043385641762752465510769,421299789955531914891981901335893897088592025942717728267280490967,421299789955531914891981901335893897088592025943330294788859273699,231612230569056647906424908710905791756032641757405251286230883194245698200042,231612340996998196555445516649389231195990878431758088777042776932392912069119]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1494861606153160151687020507009929311018830310825616562227205228071810773523248983189755001753399558930427754052088324646498239286460005381387727567737481599311441044240243872340869675880554023133669892479235664008696481592559770104391725081040650096870287142884055949377862112390094323431403238832226730723108828116916607278233765056541257600307206093663570462938939830509673077463185315434493919777625377602134833210971430856304570061215396570013361249888363967718328817148708852062972962089835389932855171945289383883119561991399661978809122042355672049888654042385250042496781776123271685485909187904923994222937741647071154954092584476466506592504519905424829968168498711060321723867334569393871633082940707356667927452026050059227665788806652129229160524572666680348500882222345213345160141487145042529355219172275801731562664292665558578461359389948572397984130743550022922368877015498311568385727501171920321194861680227911840264417911975767529050878361411670399327933351766953347228535076635800617729369241719713381436672803177877170967892653494989278053001722469758960442838861824948104682225026548692173673653106587812812567634148794612752676937445602104726437160971535242968350388837172202963199140949783797854838590422195976674542794004929675068530079169894734481731238819143304194017013487882043032752522660300335170570492536947040446218579043841417172767270917976484631941378901150181732756209174405535589724802897250225494563982949090785228094559218392785876319802132870646307844368829566972827085917101050772670052628912980168987668711700553400949645545839124272098893897197929301446125308171827284521220245883973942467664659045043801778990042082143153824041775142653246000220699258118148157252943194307781233616242432290484217364599744032139045155748169402037915457541671844039662413943424486988392440064233946776011890759156157054024275483797701015374139694339543764105093751733273023789516663378596490380388904698747828004905294763695101433647478339682971694979992796144313311987061625629560743628575298087403772834449094218706639444482465661136432525239670192781427758895031538957802512937004669817661559196657933307503891758913142519440949544414895078684777238741086581167430741086619718907053632524621831763637770512449193638554274423820220982087777877847508894088596893861299193296548754428909229872720263609804085489530740745083649063727785419165135646860673010910690191805872601249808445989523864503120345027745401674962425354252283834529245555472932022291070659450667981172790612194002440421113703974371558728944786014667814285289272133155789191391499202214210351744376850119920026162809867212266481766062473455497624807771747920517217659607152045282024856881257109056647402662607544422555154698761087793297021896157435542467511010847459588663668407837308700355668990968483214652316744551117611694899864012638)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [24989077542822274594695100035408439,24989127097900398807960617239749176,24989077562165678022358324240359993,6277856094215278542039421367247900675709625834154919076412,421300394003989270560065273965546914290405560268852788563172270653,93547345415674757449908239448336672221642001621566,167502525477800362327216208232658149952,659898755682819679046097229839937969233556692945574133323943518792,673062792141389327383336983300396773273418579870642772230732390985,653316737453534854877477353109708567213625749483039813870549082698,15543218807234574462758831624084703504353736786596017575865879467602841670434897338955,304684728399065841694843469,51428197180698687242941334852692541989830074765752617726812754,93547345415674757449908239448336672221642001621589,51428197171702047468473192577265947631468366167124542074790486,93547345415674757449908239448336672221642001621591,653316737453534854877477353109708567213625749483039813873502429784,23071475820455587611859694774186436046698248749969121258000494039561938165721954427500,3763492480381300654498920669805,27260667799517253056828850416558702,3109777922941762106782305297007,1715311622122106150272030189989360913496447047895552103209921229891481559203345540147097543296,2228553227175538874366638563969,231612008917846895199400657774280063840169627984935057452305810555348974838404,28272950307354357324145588107211921855489456442071590593939955409863451269,231612008917846895199400657774280063840169627173311800309417218706709051220614,3090490889574412470359461848569637164851947639321504273840074889757588920220951176,671417287584068121341182014117839422768435844005892012258054808201,645089214666928824666702507196921814688712070155754734444477063818,640152700994965206540237599649249763173763862558853994854431236748,671417287584068121341182014117839422768435844005964078649259500173,651671232896213648835322383927151216708643013618361120289076191886,646734719224250030708857476379479165193694806021460380699030364817,15543218807234574462758831624084703502161261268698511338742059486391240149612995617427,28272950307354357324145588107211921858148318220515426231421351955946709652,28272950307354357324145588107211921859477870784375228731577359351133414037,5298050819885056251566960446500693321266787471055165696722055633740438,28272950307354357324145588107211921855489456481690508144646393082039902871,3451287879315717446795115735743642804625177788339260167219260615729817,1897365577055001765473490188486902282978669585141347077516422944431216341752619675,231612008917846895199400657774280063840169627498008614914468809395075396575900,28272950307354357324145588107211921855489456481705017321111672411892916893,231612008917846895199400657774280063861951022862422749141852164374688869819038,2786652447415694773568011583906840094644967195570449111317244177089722051469648544,28272950307354357324145588107211921860142484782267686078435998664294703777,46493614679860553389607310604033787090515619782416249826462191852960260772,231612008917846895199400657774280063872840058603912572505608406567009941693096,127330048468865633998920348664501891110658967109102713657561151676640973891078893148807864,1897365577055001765473490188486902283157102779288967160973679708016295109010039481,1043087757056947273719155496259599491806863789280529500859182476262561265210682924678584509136,28272950307354357324145588107211921859477870784375228731541319558460580561,231612008917846895199400657774280063840169627173549525905308719862434426004178,231612008917846895199400657774280063840169627498068084400029020923261944210131,231612008917846895199400657774280063840169627498068086817880696181317312651989,231612008917846895199400657774280063840169627173450470145556330938771342172889,3109834742898240070094595465947,2535573237251068093543807230685,231612008917846895199400657774280063840169627173123622541195093068184293614302,156672362687890026853408166997872649335147310531761183851035800480230164085734480383746795,159525534078327720846816781725419086574,46493614679860553389607310604033787092511976864215165485927368460155527920,2786652447415694773568011583906840094644967195570449200448927005637101844206592758,231612008917846895199400657774280063861952352496136050773991601755797254218490,6277856081061540765940873344777437162169144837115720934139,45058051439728116121820881384680165796405789116204810603507943338566132478,10884026937243816481697589070641883358520156933,231612340997088709752249944336165997307097968054123323214027193015750352347930,680641833933955514620773894657948395283250,6277856081061540765940873344777437162169144837115720934197,1222348915849160517395066333394291398521970741251964164229818832989404940816775698772335862583,421299791304142958823072040453141765721891818841903108240728302405,24989077512599129068282976093250377,187012236975533027147733090597548000734150229156535869080981872825323601186063467557069643,4576211425201857358,6277856081061540765940873344777437162169144837115720934223,30992789678531565426005931521188688,10304702158944044785323150825923409,3783299521305050683868794790738,24339891873029890508270741239014228,6277856094581590648012010991495193477576463046411734917973,6277856094581590648012010991495193477576210844832602170198,6277856094581590648012010991495193478609642844126055146327,6277856094581590648012010991495193477576390988817696990040,6277856094581590648012010991495193477576535104005772845913,51428197126812390588514394042328624968307123145967880756798298,34683500108955326227291,34683752310534458975068,34093276356190658503517,30256281531265033839454,34093528557769791251295,32322316867520503620448,6277856081061540765940873344777437162169144837115720934241,6277856081061540765940873344777437162169144837115720934242,276876482852898336198140771,379611415068972046080713572,461828406966557793710744421,3644649025913052998198540936038,22068380863841420268078161786577767,28272950307354357324145588107211921858148318220514216124865935441727890282,77099524101784477581073898901311267691,340173277391901187270801693735025766244053064213468804302431647350400213623660,231612008917846895199400657774280063878287235336336880721719764253811044819832,1157163764606456962634476071365191297368323752654564935887806653693380442586608838710902530940,2934978495668415246624504094567518986071635746775455377521278255912832301002302336,28272950307354357324136607545025965480153972872329480441799729540868252550,231612008917846895199400657774280063878287235336336895234289781814391453819811,28272950307354357446751218783672648629848842108314645920935437880985822185,421299790887379002418258643533840958629682256143412523421184730091,3451287880922778105663882799481388889360656764423973862166779456562157,1043087758999653224841967754369605582366261303140837558141342813959422276091323447566841586687]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 64500060329016249891494536092436805040580046913752090862035958333983068203269671627226592822883463795994922179720212605125584576632709755043832818126552710494098182059433458116289891728756005287491948555442845787767734113703434148213906636488499620167278635654363750024058155273228024132396555614892040733766643002326938133854110042738979940051950937260709355561832967714966340755464307460389710933143005360064717895849212764444522572396236393479711590985845329856557586526617330035308425185064408589085440491493889897534230575505428751297867257022226095271532821573058324178542041856359293357001450259377041860044830963774018240368128635107479985181199259089393516475822334781981918874205089639140660732025038038746861156008315401437047811860024437958288124408289647209940617435365938474989609266983179598863429812071220197723050229696195209540297864616865183329856504457200811300984142026920144592206083092721561568289677735915534399684679422973916996794369902007264652250764627954395491945975772522442335909182554245365686525433052458036424223819743255243887118762423350810981927402562137362489863300769742433002941436498800978340904080960696010594739005362883801809816301153259996387649810999567061994324820670934534596006260440288375121992473451880587628643310747097581635403680041526054676452659957893816575774841659610643191912773654576175212843017808353689739999880634516497765751056614929983519360719207639673551376913859456111222361376650542688787700060488964596647992061204389035788747768657756798796906186586908496264428199823847597657892904395870940192043942770891829806270534938310006208852185784930052673265234956581576887417576547870229600552457318672714120542497815309413989917022994322123052816572810497095807265999021313069945656872401626231703838500341097246369750070779987252344191451368491451684287808124806529776947064715886879410989486321945540599533935312515716544443594927633367529872794456824548028318458495288019602174470482470757566060480978264972198495141341029413335708178244965387426213757629754486959854009965067304168508492366000667495897245640750941744073561553477378491755878723185208498784761262995761243508052758146955044208990265054102925231817837717760437132776370172772810192067441955963253423615223851921179753783490343294777830617496144213366348584978892739341935260073442119139107644001237031132243870193328500931439114457162020091850725591040388651404940706594011694470710365402652452692778673482785672585621000463921051850613940708557740670557741210907513170262537593981340731426314477352175426401599783771338786773975545310275434498517853566950027029608406777482504948928345397256696299754838105712829841085997150729267121108591078663691495764806586362376530881045680109732274720079631696270133101817192590063221839238172634757667194352130634982003465793647354492515613396663436480169704744294186844243324093707282587198041505858042417438686578232604897411756142649227576977817858741505437249804997412273314401061952337821179034851608470793854770148907659478863609886425270570743842431820475279287314514279985049231982421679933972837820578148385290101980971324705495816176302990135699087786608853508505999985955578815365065609172768592269660911838818101873373422715350553950975389217589276750593429071724521307308637213752172399090175487788008976334473672447011774537953609612)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3070244840157428127490381030430,1548274672062678291198017643539791904290226640345874571618350137276888411428613088653001794748,231612008917846895199400657774280063840169627984994482200968967652431656920253,1711237550169437178099493298612542157174344111108220219817614497671521880463926888670696088781,344690663570756342297797155653029812641358416602105116620641032336993038607625,1897365577055001765473490188486902283157102779288723772063272624591666134614975755,188998373054526158593508013127416003941678056593621254854336820991305339319103790966547726,2270449032830585409643266331836701650068751,309522645683327904588473616,1897365577055001765473490188486902282978669559218155667137040429420776928676717865,1257883702847082989287178282291,1897365577055001765473490188486902283246305760083414261240880462584104205684483380,30505942512520507678364206554195254,1372178028959599354286951664639095833371964,1897365580478335363222510373747034007023847910751039753089297535501813636943750463,51428197126812390588514398030418369479241183978948394774865218,270826244863569326593746243,37192960009647294948677,42076497017914592565649066852176490802943267122026118090623352956923979078,2535573241531181121590287443271,1263089635375850239120435247162478961743000109125193620927533395301148222682262787262703445327,33207904783999414314323,1548274672062678291198017643539791904290226639614989948481708062016809614099254736776585160024,17243276465741909504952124231523241135234217565398737695753228311309391851509625562458,51428197138786473681572447227506144445971436940176342147310940,231612008917846895199400657774280063840169627173450470145556114741795140216157,3451287886748713243626000099910143470487968916690389867098211836667230,309522645683363088961086891,51428197016056141954587634440416765232489486931699396143490482,231612008917846895199400657774280063840169627984935055032387883746471091348916,3451287887552280348462899918788569548639942924791026792046295678363061,77102120359165768407229123495031907768,3451287890565657022286873770786208818502149677669079534016667913463226,3451287890565313722330710272289974093659473468334866228066383254169019,3109815400085126236027799709117,187009080108887012024886484134828720581276231990431863984007057609995341810748546143135167,13918333618679236702878782459757247596200225183713071942127443028641302461943883726383434192266694,10304662541230402149902887970317767,5675490073225165208692298657718968150941403425807515318106368220243401,3451287879315717446795115735743644801306817776757777271944299903886798,85080896402675740247773828800002205137,3451287890364691666086336130288479508918414818744696394471718333621714,231612340997088711158688576901612747440776863885723063545277573842682364208605,3783299521304600310704133350878,28272950399514264355345244132113394220922635076785809585890823912331847135,10142353740759268602423607259211232,43119472575099836357352784507198498557807127045610,421299791132635172063633157722865314007979174545026868684185576940,83086567571688727440144357583074665965,642526221317092234733374724950148107412974,20690167500663479219069367379437043,309522645683349901532931572,290165220568247309561636341,17526121473371511968435389931464183,87698216571441294555004021119568972601137163412988,143573987278232572819075323381236409854,20771713103856247263142333888898559]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4465126738256629635052790945195096761813145814867605763619373110417436842320168134821954044979657552873756825640267047486700123783093361757949622426081087281103123038349354806514911628521566279021683401210667974210195656110442938297038359251259537390776367772032058956898931727409250827998029668380829206421957072814500179912279519685934987316598883848338996233801543029301088018168289043793767081606216047772621497467230027361510797642055133064889975782982901051759445142677785553141543692567375808731390815053928677299191954569793904650326901831211212667303193843089757296202902312270986696187174080703355830738484233627363253688827761868976119144559024739257584183167374726820598606330720878656188546422092304153751600175095430722187457221379198225366265699723678173933708804507560601220851823858545660309058260987436899499972105018503274051199356829788549656685078132463210176041048048640318285027210126511234889389824285601089688078274900798651225676588975072207487676282311379443122845356212999741402929673152244655899659061408806068252959403943919056694000323278875116197411154879563427367301342693737302825212407228957707656066784687607544872757833380005142063113151628654226742952947799754069944053746968901643975559698104657735842024960835404425144052998349548641305743221248626077280557064568405190545383082223053419847713924183422321535708859174398027413419978121716707578906744356441118825784599121740635418888510137041435299554900460128123570629401884080601878386011666593217702117251102642574885846161624653399289308896145936000547625828081103117613455514644951152368919183561004233027859878697569868319733052625371494575429560807708089685820845590014276477862045640378903966051974558726812154052281789728507643833274182102747108693961760691150409718838162372280424088376788355427344501568203769755276884588748176786205119468385485622640242706799902583095730498469868111337432768008984401107332208211339675793852859151233753117244444377952690645226420426465854930007411383269527476327388389296015775035711090152770986037892445542892342877333139847271545378602889114888787556734018390894910930236923308407091288451991309043534792489901817631907072377683770852651731025342293022467789541556274278861858951630906877575241032780318116586142415411306978254139433133795630239722131990935459347229400027248747680491990936649837191625783206382848465921808892089976968412124887798883162125871548777958922678916429071241391557194201351947912950806635222213429886247322416252794980872834740766656286448647886935591151078802264631301811694691874494357651069382912049551061837977218037215683365267351258554490586112097753628385800270059839852986775870546861566824902542058734359756203638239387615318833463256861686936991148406613221751548813509269360074828206826115415361123145395211119519758577901844565925876757741019764059927431766501217038612554941902083101158747523390631247140283143248878268600406314834061904675789245050485856164431035709391484865677396978055694448341450554216215946884874018606300482700739830934987803399531789028682350323863560686944)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [231612008917846895199400657774280063840169623684568986217250209283984356582912,421299791328773647745447916947198386007489025262027372495806047746,8544974905810512066307321825358639038288168720618857570069909593382550262553093463857831135192686,28272950378119892600751272155548485183920896711710272139206659025638434417,421299790862880034622269754936984402628606067525062176398837982980,1897365577055001765473490188486902283290939923569874985213032484071978864703481624,1548274672062678291198017643539791904290226639614945319763404492139395610858796055780979812281,189001529921172173716354619590135284094552053759747042675173879360697120819294470750676928,25151356591633120091289259034322881,2693845784153945568554172950467,6277856098234408044699404635776182207716992021701829765060,3050424504739119251528302045126,79098477856964525946639844992451782602,1897365581030744678660351504256856104500655110681793084168912144859423944138729422,355559865055523747204977840020245472139136707729449752125563471760592433227740,3451291182176122783220185603101483505421643020996160826058361468102627,1548274672062678291198017643539791904290226639614945319763404167561406320779664023524775700458,421300193136733738186057812878599060720415407246059524372772431851,2816295222260447719596445756069064199055404314303714854321542925867313465096316913,207408561427552130084896340212982046257014104625096227255284293243435295166492966652913663]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 951202344321766961845706584132961458983584788867409219802309043187210469705504591843718569007622610247036506559136250030059352152269792672789748183703940195228243942307223670063729849598725588342825502555622938344155642943894274145795767032802023978775982488529892194472277784469357366407296945957527108706795573794055152218759589654017595964241102383073698180931962918296513951573855402509602803558667525719695138843143054967055154306688236685718414376705631546526501996064248045447127826373733922844845963614313320673075555544025856627947887333943794242854398195734622202121065982091582102501451939772416172041778539794567867400543692286660749939876829769688227242906008046607937641069422901871384292537652647864464522920297498584177789382655193234485934940770322157578447863256561322846366168361526707289713019582099467548288979706620422683560458268080650040341935969416906225326454801792304723012751872893452253228483039627272258031633337833883858418413807142929333754557841546997208536711653143014278637731889726401467409882861392123696851267809706200009174284754064569088158632595778281001565314213946940097028164546701444238676276542228350976449563337921498809999831586669754342069575998337584012396756160442853618822809462011294972213515900430563344175247156188709985788039942379915332167255620865142736491308718507388104433256066293129620011675869702001848319901418460925005043555443712093245631493730024811012508781848699910332358963655931279907509386704459721927980916951771345606669536349452643078534411825761116852308479238059323259637162555985709161573147483180868488945588567987066723399659577608197049945741539024114491227664579283716449618645416859446551249676153855925412212645781133816375785393298893321761771433738408420092934918200860528699993557376914165355497981531887657708169751371096824562367436336488255688332497606206408699135011292643004161017617911713822678538716812617288859345691900395918609780223648637303387941146606234939520222704376477024648712795731983176218450464067170264622853727693002950237753854867790173908817610306815464026661585933922448153651673510847687820393542325735018884731882797562672500518446542124510637055845156843742072607619205036359521763335733284987456728922149687007011082329354944748389311767492992063597498792156720480879719227356069511082671719052327693295939044784803736494311742135815641882797366936446265084649691877313601886788444818524446136012375117544631696720972921546163712639148676994890307797456675922673033024293999872143871189244608769549037470298418358618875613612541603764381976850819560525763217948775954888601428960494716850581893892249486975540873405466033984876598140633372622265489105263076169177111803011045112863640296072121219170057848605739225707337850741940610357710785534808937947752532515266160817494300718356769553464721236888863711062730817068344998245263276937352358)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [46051902913665957307211486228848057461558992236732717006077811519338227718,51428197135797336967177797089176397499184486554611551882094599,2934978495668415246624504094567518986071635746775455357708192555112430844534761481,3451291182176122783220185603101483505421662829246305597646337351821340,12667977631526557412080480829491201096215570477,25151990540258574163035410297301041,77103986350752824675209187641657501748,51428197016056141954587634440416735517088265921373464710359093,11330150702989952705340759739331250743233914940,3070196483124643542324197959741,231612009403190118524120593914520433648684912686363138838935640372729876228213,22828642208927371477994762035833496183367947895084944956174545022622491896009628493947,231612008917846895199400657774280063861951022862462326950316599182030518659210,28272950307354357324145588107211921860142484782270105700890601409018112169,855686394466323307309862711340255626615961893779772270541383719966652064345990997395748489991695111563438,6277856081061540765940873344836870373312462764854132517039,766339853645207613029891765719901553982657604984940720,766339853645207613029891765719901553982657604984940721,167502525418376822147102688461461039282,51428197180688455883991807967804196327863312939369359230806196,37192671561571064391863,766339853645207613029891765719901553982657604984940730,766339853645207613029891765719901553982657604984940731,766339853645207613029891765719901553982657604984940732,37488323869908682713279,6277856081061540765940873344777433533767796042993262831812,28272950371537271499965662588681345926018791120795570529892972598759434437,285340734711847585269065977,22828642208927371477994762035833496183367947895084944956174545022622509910408137976058,5136291139882152412798958355978575537468660537356703868484296015259899,85080409565408413653186610980935477536,6277865082084972717759642833826848915152066219432222566847,4169529558383587914401835100609,499305107032317927720135109,1556422815968016235543091426293429416934432513920359894325753734399286485911152192266933283270,6277856081061540765940873344777435953242748750722214341063,51428246232511442649665260361157111904351568479144160265939428,421300193136733738186057812878599060720415407246059524372773120489,421300193136733738186057812878599060720415407246059524385658284527,421300193136733738186057812878599060720415407246059524381363317236,573443560039045029003546993027869044576813180572685101010058113660982670217820636870099593390507902511615]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2215799452440439767560618466577374521617016403166280190972051392272339292672984469420170302990454106315543975040067887393567345937905377583271067974146886178382412810984532130628855252704666499762158189342497385701343797735728970487289033919560636365690054754487675622315198361348255089428565961706612972847374421245158993216320572025298831623422139822390803940515134586876365777324751762872708365869307399218226201365275556517642525422940987846255811573933289179671764917070982498809113324506932180785898434068873714633989135600365966449405471136607566108173434845472689430784573068359313516096182015341245465460423322733988720081939209508725623023543943715822436978978185400420645708397344487721882069790700093227532883954993770892115134899738015929422036393995312184651776748716607069272157669346847591725784844379237136214974189276148295037229937127646083901446156310985696193818897138519510076521540203089106227461888610918474617534602563557471901988970888437143257457845829138843969000028902173407869930823288224715449826080756184564221865442495315498381711974379178108734914420616495275476278352988173659210842507819900049814683564721467689359979208910931460589748256367465860781778552045118904234197435503945783032756062996142189863011440580307769500419128692419695766668245338697893360610380116495253077517893156615175523509090872626055497713169566999659320540273065616249487212192622768546257539751250238241387876777742977289158055299835061063083760961736307844284715581471879819379467785101595739246037744617023701267479327436198378186532800157426651731002458387417626781622625401305246955618483886877916433523865385182754540912463674672502432323108270657837262001393698379836926691469532771041551850838903802270264870347366070415599405273904267214886137211930278966196113546463329985007908895207335396060793025685374162677894147750863489696767209637856401562136616724067268804200286677821464141257942924240294131272687496497092990409121593197042578023544957756850950699145266759548101955774410887701057199236359660169616662336849373576671954528652844499736995075284807270440053850099233537076760992739948005038737555126271458056155198370826081714450400182427513006448144059613765820083628841330155180627606786318048607552494091412664167332730227188616886625212182514101134604688866305831135045368067608620605561199035888282508236468217756341315139034805883694905896298776726829524246372113671250125425286575285836419744550392801184964034093372099305806616160755427608970231026350609844325138746464327430953131979787889986248075452157541820847118531318121996367513074988096479535002921449121616461874693256614615444721211441313740151706463777697697174569692459306286852983329047355561018410732468051828219180305289779724638402688237340684647867917610568742226184338468454459293298414123302730191394785643663814049895683090570569095747243771039831747052536796138472201656420966775922302004079721851918068762817123668540083036748260339086492710606368145426784948083584316127925139936908012072203003205055909294490900269348)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [653316737453534854877477353109708567213625749483039838064905628195,24989077542822864854470062235626020,25680462072491843955240,231612008917846895199400657774280063861951022862462357174052439418910601554503,943036986223938867274584053407981732868047406464281316726126341585805406955709472263388560592701793380960,187009080108887012024886484134828720581276231812009568842717814525327189947018902781995929,31364986687695637567550325753922547298744330378548633825617524243955329951,30505982130228542485582658313890720,28272950345206184960920331788602008425483037811687142011779102524678253475,510157840966589929209995034227219073280134983466840765372874664869,2104868625986633142636091594441799180681193630457979204548910978681685723191061414,421299790445969403008144975782920527522177933432935515831884491688,373638685880085391153689901905201789604671924353776781752595261893334427872177,28272950307354357324145588107211921858148318220515424459597073185988193202,2693894148418088044185012939699,2971192718694023007226758048692,421299790519529188969707640984121184825392774246634993696697396149,3451287879315717446795115735743642804949745878946056135940185726430134,3451287879315717446795115735743642804949745876527760982202027449559991,3451287879315717446795115735743642805112044773483304378579224379173816,277154422952952320513021970454779407289,358273742147023345535217784981386594979447722995050702845238349012746026527674,40751361719330804318461593726619301914075972549495600845931726362437921723,340167535084923678414063914051127941240836069411870180475780538962331903863740,51428197189660979587995327636396235578170500613911411139718077,51428197177702242663548111011371550865242111525779266458004414,51428197016057238348462689949030634566383180265591291988585408,51428197016057238348435466030205554982105788782017924849904577,421299791083589329174853961055992974839431217048036531274918833090,421299790740274405772150900520896712388258626397098844739818138563,421299790740274404310649263189993794184573793680815825083885595588,3451287890766573287733309584232410038418545328993359890232621571681222,3451287890766573335623795236291436862116889927440521878318219139918791,154209028426805252017822859479105678281,2786699488394454526122407475077331077071282697384032781676337710595760624124210122,3451287886748713261579816071644585850736258153876667264860502558944203,51428197016056141954587634440416735479610826688798295131139020,51428197016056141954587634440416735486865120431029731750030285,51428197016056141954587634440416735479610826688807091224161230,51428197016056141954587634440416735486865120431029732287097807,51428197016056141954587634440416735479610826544678701491792848,51428197016056141954587634440416735479610826688807091761228753,51428197016056141954587634440416735479610826544678700954790866,51428197016056141954587634440416735479610826616736296603593683,51428197016056141954587634440416735486865120431104509815204820,516739859195874753378614910957448475300065926929375098027119651797,51428197016056141954587634440416735479610827301283441037716438,51428197016056141954587634440416735479610826508605925081263063,51428197016056141954587634440416735479610826508636708185549784,51428197016056141954587634440416735479610827301283441037323225,51428197016056141954587634440416735486865120431100109621210074,28272950307354357324145588107211921855489456442054663123708156578260724699,42186924959463241586248022945972923208186371232124341164779793229538634716,3451287879315717446795115735743642805112005153349005406214552527219677,4233132926532605979677613350563417909658120266364812236958170199534558,3451287879315717446795115735743642804625177739977947197577036385004511,231612008917846895199400657774280063872840058603407455488451966439499806485472,3451287879315717446795115735743642805193134791769219880094348847393761,42186924959463241586248022945972923208186371232124341164725756633496071138,30039851389111849320362852628365358411871851424687160912265432369916685283,373638685880085391153689901905201789604671924353756973502598136317734839593956,231612008917846895199400657774280063878287235336336895228682007662377787894757,28272950307354357324145588107211921859477870784375227108227841072019975142,28272950307354357324145588107211921860142160214173453980585836768304049127,15543218807234574462758831624084703504719112195935389850776507773027462633188341459944,34677824934155108185519008567815519515918996653921582001084874901863345129,127330048468865633998920348664501891089705052402408386335349423371894685694659043565022186,4233132926532605979677613350563417909658080646230514183314630608071659,42076497017914592565649066852176490800947072339124159743730594767699356652,28272950307354357324145588107211921855489456016182737575347925937449118701,28272950307354357324145588107211921859477546216300340332500884648610016238,28272950307354357324145588107211921859477546216300334724690686240906718191,28272950307354357324145588107211921855489456273679101892815430195593784304,15543218807234574462758831624084703502161350526121825063258972847155613409286623210481,34236113167960512103123184192629789886962125679735318701459986898149256178,34677824934155108185519008567815519515918996653959059144340913355302185971,5567650286556562649513630597370889628003178722321199717383920293948404,127330048468865633998920348664501891089705052625394060249497253093543560616672691154234357,4179213033198304700088279320389378648310806357385875814270982278458358,851187766538125847534409567384631458872771762552733610019146512014628657139727721557290623752559448730619,3451287890766205488803501770906404035132029254789291392843297507159037,421299791279733781302283777165481372503426324261920459831702629374,246086462579604269632412488731569016110054206870442951733513963024871665708031]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 475700434968824283322836984268063648414278433184865277833014828057979205983929869231935840536883875394205704264261769628849351823718519214295278067060307088239877671332122915049444095018306520659437707461682479903501453563829055649873367929691671494306799209437428132095908970046529940319491001958155699697312357910704888809171459329457257156433843378533346394850753280242043498429147386538952913238917991851052588343812697164196742197994976225174376454762716238869610967055227021914031143228066525321666402070824708265409849740797359083363707912816514095875738350517390526755611509335493389517554797006056351780033600588947446650760258403532034398797313728475247660873383743708590020627832235032887439389412013020429762419706581081864648250996238583428134859947789238690005990451644004603222718197306019736772546425442106761044456733302699840705943285707147786846316087691947808198928376648961143970383679802946529684043794249996146663698955122677145297871745019801407050491771459895620639998634613209536960141358270003919810443132253254687774856573664731280383427298373877040050410174423786688550847313539416382921999505660618826676992594770122749718576584396409630321964795121515425847828731084792974304297274693612190807048574528261545263542165357642826691402968048768041524612541747913114793578006199859390319441666151062022688648619151065394195536332715212545588531859911937269182674950615085024607518734132092767268974107817769253526103124909411469793307477563040131204843768663716816469668341423964261458411611708212322657198568631699021658939296373339518973163273883023574253310233071769515867110966732947003010299489222252264654991352803757044795108796871085702185937471355717760458683284677397400058203498278305363392359682853608541902189342790486522283796783994608058083848996962589475758127449580865634675656837511493620290950805220975290237744371618745981879609338771387115101580363075831650905726223989068743803066159140838924975877675841701658505015807828991693697607956682801721502853279368635673513719883708910234760820416698965477511705262907187391137196802662353437552031180240156246647495018508414036760744136034047302896680060590962226358689653854117938992634196878058499535653545098035623858961806366994639890078603446901272710528222218177536448857968767301240468025916558440353878299368497559843524942056453214202139857998654168920261925706803336075604464079466867351205353851328871380609477273767966018226380860377518673985828848095518337619852549744336778771283019778109651890225806565939411841096943233857893834612946567975139252185528529440835195967328793767559291038111123484486190369502427909753658988845117299657096566756129231112783765018899278881275112968881996573207130331178217228389769275355091797820841318821087631739396947277438905443817771442254867964599162999834041392182949478445578561836498363823277164564699857949844484481093291840550581260801713158472689367715282852747602257227253158295503878054351677671269507075328530172017706986645102174004063729127518527433486811483485424708845122371976999747151937504447626725009880029938716242348011542918037688520476733002043002229604857382966783211411698495207301999088358139546351474170357898342262095378121800)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28272950307354357324145588107211921858148318220515418851822921171784870913,22828256849229371585069150895364834055331571266114449321620826966652751716512773614595,1897365577055001765473490188486902282978669589790480739442601517632216073922554885,187009080108887012024886484134828720581276231812009568841825289451846747631050118950300702,28272950401158161508647752269007265745476414520854046029303172968736271392,3451287885542724985901635328766251067526821440642742078853349376797768,231612009335734297268274762655769853758745653873359889403325610092537322581067,46493614679860553389607310604033787090515863171331495416728170952024435792,231612008917846895199400657774280063872840058603932373497180277656419872713816,127330048698601662836836127225432784332353952943131705680058996903509622830718119410838633,127330048698601662836890050410378875580738453173376043321488306342815465710320488840473709,1897365577055001765473490188486902283246305760083413993792634665545912723943894129,1043087758938944821959803292961823748757409416800421621530057471120072610915251214421507091593,1897365577055001772055910225866527154997696025774974535128133217194626513535675555,2582560197898353008203315093604230396839483029238841440454287775314404765719311630783413111904380039414054181604707314927,1897365581803902029180897552288316763166160520338612672149278004382837232395627905,3773394791327132342464160443788,631635856185367139739608831080036301155830,6277856081061630001590104163144036208991030650559748025847,46449475766569322409092526833190478592848514096203440992871577701728849414861659002574271243000688409381412941311]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1736782180311986384412649463674179830713480409605479610422514699293633353941946706055249904601586868063423324780197722432973112801174297617983439539521984621230882937254165503919560590510681137001188298135229299866413431804200341693132781343851985136063100747050182044317646429115413817541079967964236025112112284091653444872135177826421304837745669832406989402837017834857522025778527094053129576264777151586754473057637710769200789984111536395945177169250758919102986490739381491880001503247626458287471570426705826821444913962862342445466442729137230238736979856208873084758404767678969377523487804037213437438661190725479954260677060829172594568764588827822444193412751029670637654974414048421784586897451164837132967067312933805465884311924464174017492406050413589308398972502273122345385498622090000973045684052381955538205852008304751248267061784838691341851779936088727633545466444321854601837505609927274130631672393577870281901875122732495292187420293749475187660830604249565442391270953991866526541730762522537580387299663927515271727279891806991873981265232613685582578314367281810963757597559668384148419080754392924181693324617776804948105025235162509452120532668938673936993079923361146999676283443303327235945486886760007733813149230659121739209028222862731015629171953204917041826157237829454254118600412233143296917479081196169206118861106996480626434143064687730982803394262444804576282681107891966631226139547884279734135601036259655060407007823571383458702219654877251231907591572135838454218015677312329808223762832781297371701540604911665651235370330436490852098470580367797122436764928988046056042523774414131267287650706218825349396020012762059143583863487329763717629710004750554880083344162275039502966375386925419125781695555292581826236782803389107098569040806240466244299103417170907204164607183729592219702900784143380655478168175299568827196805868436293610974642526484144579969698703386901979976055511770639049768888939558772248849512921827649660307386994753813141894717293619493723076610741212548765456070193506510429325592414266054488604713800489054617493541606115772144885224112537403612095250243629415813942568314514402401522708175569466737131493754682094680167747518921827232924696505887652032656510140560749441123641483437340784664945321603318371214470862094342440231536600385241401072306120538024979849683551828952657968062701358283455936361691529011652679549563151523551374273609819581509256080857066326283897919442761529412376159994576797950794867509854022797156152828970291946408739596305310530630235008887379260285321926789946740502422863822503057764111670820546373903618619121529136488111078872418567681857282963796212839274979501737049755730258488227012705338535552797411701787831941399932212576839343565967948616980767671934651866888898487801463584571742802909780292008309057008871126922645579424620730254912736548189563763349352305901690346861392866337840759793553343933318336)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [93547345415674757449937959682605170163898631499571]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 308 s15 11776 (Replay.Compact.unpack 308 11776 492121958993535357263953031673768731246202206197117585747234493311355607801781877733720637936580280975436235851342504285893458090089272076521245599560795587693126076595942150583222016237892111873733147964233367343005363777315184494804797365586834055477863792667319981512434540420730747281131149174122112791975753278960302855752112583203325670995931850836183001286813276916747323907489030224366361417711222472246073319106821043194522287691803388364261788660818945513175267047217431452242733702126867661851122404077599267471571749090136695052019850551461675813724564050894544835276411906093211279528137060738373224518439772904355075849827517941123141797573387182309268003461531791013231112430681859739595469725458935679961430601635680317973676916246210486701681863534906109309490099066648222409335609150801396846109500699300964598632854125775202988442842153623034201067778351877914635239943370689451377961004670297020834087021394011965188113860146499460486717161456367614012469120914200091295233924818022971241113686866863350020194856228832682507303343694820218669819185600889282195658710328903929875617627732102565504307947117983384456381602121707899057224342204914868758213721719279036334567148153638928102868911186698206229841273075939185306021965090728369561145010531250711816367894974392164067005329231687822572003652369345910231608106530450565707503538614968196707959871776339617181534934875868773298146410855506507855503932341463293145175124624798715507101945476693078687650550442627679593700513023466932020489091517264048695925993700722187225049947609453188710968441452819835459713441067482487122823255802636426228439007905521747812050066247250303662405426495246006074185281144427849096701901397413017664452141874053074572286242049788125)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 123029094814648457650498548688993051015667978006538727651470384012443003125760 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12083
  rw [show get s16 12083 = 123029094814648457650498548688993051015667978006538727651470384012443003125760 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 126 = false := by
    have eq : assign z 126 = true ↔ Seen z 61 1 := cell (x:=61) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 88 = true := by
    have eq : assign z 88 = true ↔ Seen z 23 1 := cell (x:=23) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 58 = false := by
    have eq : assign z 58 = true ↔ Seen z 57 0 := cell (x:=57) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (123029094814648457650498548688993051015667978006538727651470384012443003125760 : Nat).testBit i → i=53 ∨ i=116 ∨ i=121 ∨ i=156 ∨ i=169 ∨ i=177 ∨ i=180 ∨ i=182 ∨ i=188 ∨ i=193 ∨ i=252 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (123029094814648457650498548688993051015667978006538727651470384012443003125760 : Nat) < 2^k := lt_of_lt_of_le (show (123029094814648457650498548688993051015667978006538727651470384012443003125760 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (123029094814648457650498548688993051015667978006538727651470384012443003125760 : Nat).testBit i.val → i.val=53 ∨ i.val=116 ∨ i.val=121 ∨ i.val=156 ∨ i.val=169 ∨ i.val=177 ∨ i.val=180 ∨ i.val=182 ∨ i.val=188 ∨ i.val=193 ∨ i.val=252 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
